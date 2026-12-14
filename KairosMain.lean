module

public import Kairos.Checker.Api
public import Kairos.Checker.Reference
public import Kairos.Translate.Check
public import Kairos.Reference
public import Cpc.Api

/-!
The `kairos` executable: read a CPC proof in s-expression syntax and report a
verdict, as Logos's `logos` executable does, with Kairos's checker in place of
Logos's.

* Parsing is Logos's parser (`Eo.parseProof`, or
  `Logos.Parser.parseProofWithReference` with a reference), unchanged.
* The refutation check is `kairos_checker_verdict`. When it answers, Logos's
  checker gives the same answer (`kairos_agrees_with_logos`). When it gives up,
  the verdict is `incomplete`, never `incorrect`.
* The two translation side conditions of Logos's theorem are decided by
  `kairos_check_translation`, which `kairos_check_translation_eq` proves
  equal to Logos's checks (`logos_check_translatableAssumptionList`,
  `logos_check_cmdListTranslationOk`); unlike them, it visits each shared
  term once.

So the verdicts and exit codes are Logos's: `correct` (0), `incorrect` (1),
`incomplete` (2); a parse error exits 1. `--no-translation` adds a verdict of
its own (exit 4).

Logos's own checker is not linked in: to compare the two, run both executables
(`scripts/compare-logos.sh`).

Options:
* `--time`: report the time of each phase on stderr.
* `--no-translation`: skip the translation checks, to time the checker alone.
  When the checker accepts, the verdict is `correct (translation not checked)`
  and the exit code 4, not `correct` and 0: `correct___kairos_check` covers a
  `correct` only when both translation checks pass, so a timing run must not
  be mistaken for a check.
* `--reference=<file.smt2>`: check the proof against its input problem, as
  Ethos's option of the same name does (`Kairos/Reference.lean`). The
  reference is read first and declares the symbols, which the proof then must
  not declare again. Each assumption of the proof must be one of the
  reference's assertions (`kairos_in_reference`), and each assertion must
  translate to a Boolean SMT term; then `correct` means that the assertions
  are unsatisfiable. An assumption that is not an assertion is reported and
  the proof is `incorrect`.

A `(reference ...)` command in the proof is not supported: it is a parse error
(Logos's parser rejects it); the reference is given only on the command line.
-/

open Eo Kairos.Checker

namespace Kairos

/-- The verdict on a proof, with Logos's words and exit codes. -/
inductive Verdict where
  /-- The checker accepts the proof and both translation checks pass. -/
  | correct
  /-- The checker rejects the proof. Logos's checker rejects it too. -/
  | incorrect
  /-- The checker accepts the proof, but a translation check fails, so Logos's
  theorem says nothing about it; or the checker gives up. -/
  | incomplete

def Verdict.word : Verdict → String
  | .correct => "correct"
  | .incorrect => "incorrect"
  | .incomplete => "incomplete"

def Verdict.status : Verdict → UInt32
  | .correct => 0
  | .incorrect => 1
  | .incomplete => 2

end Kairos

structure Opts where
  time : Bool := false
  translation : Bool := true
  stats : Bool := false
  reference : Option String := none

/-- Run `f` and return its result with the elapsed time in milliseconds. -/
def timed (f : Unit → α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let a ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (a, (t1 - t0).toFloat / 1.0e6)

def ms (x : Float) : String :=
  let r := (x * 100).round / 100
  s!"{r} ms"

def checkProof (o : Opts) (path : String) : IO UInt32 := do
  let err ← IO.getStderr
  let note (s : String) : IO Unit := do if o.time then err.putStrLn s; err.flush
  let (proof, tRead) ← do
    let t0 ← IO.monoNanosNow
    let s ← IO.FS.readFile path
    let t1 ← IO.monoNanosNow
    pure (s, (t1 - t0).toFloat / 1.0e6)
  note s!"read:        {ms tRead}"
  let reference ← o.reference.mapM IO.FS.readFile
  let (parsed, tParse) ← timed fun _ =>
    (match reference with
    | none => (Eo.parseProof proof).map fun (assums, cmds) => (none, assums, cmds)
    | some r => (Kairos.Reference.parseProof r proof).map fun p =>
        (some p.assertions, p.assums, p.cmds) :
      Except String (Option (List Term) × List Term × CCmdList))
  note s!"parse:       {ms tParse}"
  match parsed with
  | .error e =>
    IO.eprintln s!"Error parsing proof: {e}"
    return 1
  | .ok (assertions, assums, cmds) =>
    if let some assertions := assertions then
      let (inRef, tRef) ← timed fun _ => kairos_in_reference assertions assums
      note s!"reference:   {ms tRef}  ({inRef})"
      if !inRef then
        let which := match firstNotInReference assertions assums with
          | some i => s!"assumption {i + 1}"
          | none => "an assumption"
        IO.eprintln s!"Error: {which} of the proof is not an assertion of the reference \
          (the proof must not declare the reference's symbols again)"
        let out ← IO.getStdout
        out.putStrLn Kairos.Verdict.incorrect.word
        out.flush
        return Kairos.Verdict.incorrect.status
    let F := logos_assumption_arglist assums
    if o.stats then
      match sharedInput F cmds with
      | ⟨(as, cs), σ0, _, _⟩ =>
        err.putStrLn s!"input store: {σ0.nodes.size} nodes"
        -- run the commands one at a time, charging new nodes, cache entries
        -- and time to each command's rule
        let rec go (S : Kairos.KState) (σ : Kairos.Store) (cs : Kairos.KCmdList)
            (acc : Std.HashMap String (Nat × Nat × Nat × Nat)) :
            IO (Kairos.Store × Std.HashMap String (Nat × Nat × Nat × Nat)) := do
          match cs with
          | .nil => pure (σ, acc)
          | .cons c cs =>
            let key := match c with
              | .step r _ _ => reprStr r
              | .step_pop r _ _ => reprStr r ++ " (pop)"
              | .assume_push _ => "assume_push"
              | .check_proven _ => "check_proven"
            let n0 := σ.nodes.size
            let c0 := σ.cache.size
            let t0 ← IO.monoNanosNow
            match Kairos.Checker.k_invoke_cmd defaultFuel S c σ with
            | .ok S' σ' =>
              let t1 ← IO.monoNanosNow
              let (k, n, ce, t) := acc.getD key (0, 0, 0, 0)
              let acc := acc.insert key
                (k + 1, n + (σ'.nodes.size - n0), ce + (σ'.cache.size - c0), t + (t1 - t0))
              if σ'.nodes.size - n0 > 1000000 then
                err.putStrLn s!"  big step: {key} (+{σ'.nodes.size - n0} nodes, {(t1 - t0) / 1000000} ms)"
              go S' σ' cs acc
            | .error _ σ' => pure (σ', acc)
        match Kairos.Checker.k_invoke_assume_list defaultFuel .nil as σ0 with
        | .ok S σ1 =>
          let (σ, acc) ← go S σ1 cs {}
          err.putStrLn s!"final store: {σ.nodes.size} nodes, {σ.cache.size} cache entries"
          let rows := acc.toList.toArray.qsort (fun a b => a.2.2.1 > b.2.2.1)
          for (name, (k, n, ce, t)) in rows.toList.take 25 do
            err.putStrLn s!"  {name}: {k} steps, {n} nodes, {ce} cache, {t / 1000000} ms"
        | .error _ _ => err.putStrLn "out of fuel in the assumptions"
    let (v, tK) ← timed fun _ => kairos_checker_verdict F cmds
    note s!"kairos:      {ms tK}  ({v})"
    if v == some true && !o.translation then
      let out ← IO.getStdout
      out.putStrLn "correct (translation not checked)"
      out.flush
      return 4
    let verdict ←
      match v with
      | none =>
        IO.eprintln "Kairos gave up before deciding the proof (out of fuel, or compaction failed)"
        pure Kairos.Verdict.incomplete
      | some false => pure Kairos.Verdict.incorrect
      | some true =>
        let (tr, tT) ← timed fun _ =>
          match assertions with
          | none => Kairos.Translate.kairos_check_translation assums cmds
          | some assertions =>
            Kairos.Translate.kairos_check_reference_translation assertions assums cmds
        note s!"translation: {ms tT}  ({tr})"
        pure (if tr then Kairos.Verdict.correct else Kairos.Verdict.incomplete)
    let out ← IO.getStdout
    out.putStrLn verdict.word
    out.flush
    return verdict.status

def parseArgs : List String → Opts → Option (Opts × String)
  | "--time" :: r, o => parseArgs r { o with time := true }
  | "--no-translation" :: r, o => parseArgs r { o with translation := false }
  | "--stats" :: r, o => parseArgs r { o with stats := true }
  | a :: r, o =>
    if a.startsWith "--reference=" then
      if o.reference.isSome then none
      else parseArgs r { o with reference := some (a.drop "--reference=".length).toString }
    else match r with
      | [] => if a.startsWith "--" then none else some (o, a)
      | _ => none
  | [], _ => none

public def main (args : List String) : IO UInt32 := do
  let some (o, path) := parseArgs args {}
    | IO.eprintln "usage: kairos [--time] [--no-translation] [--reference=<file.smt2>] <path-to-proof-file>"
      return 1
  checkProof o path
