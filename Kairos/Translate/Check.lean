/-
The translation side conditions of Logos's theorem, decided without walking a
term as a tree.

Logos decides them (`logos_check_translatableAssumptionList`,
`logos_check_cmdListTranslationOk`, `Cpc/Api.lean`) by computing
`__smtx_typeof (__eo_to_smt t)` for each assumption and rule argument `t`.
Both functions are structurally recursive with no memoization, and the
parser's terms are DAGs whose trees can be 10^40 nodes and more, so Logos's
checks do not finish (or run out of memory) on many real proofs.

Here the same values are computed once per shared object:

* `Memo` maps a term (by address) to its translation, and a translated term
  (by address) to its type. Each entry carries the proof that its value is
  Logos's (`Entry`), and is used only for the very object it was
  made for (`sameTerm`, `withPtrEq`), so the memo cannot be wrong, whatever the
  addresses. An application is keyed by the addresses of its two sides, so an
  application that a pattern of `__eo_to_smt` takes apart and rebuilds is
  found too.
* `toSmtF` and `typeofF` look a term up, and on a miss run one level of
  Logos's function (`toSmtOpen`, `typeofOpen`, `Kairos/Translate/Copies.lean`)
  with themselves for its recursive calls. They return their value with the
  proof that it is Logos's. Fuel bounds the misses in a row; it is never
  exhausted in practice (a miss is a node built by the case being translated,
  whose children are in the memo), and running out falls back to Logos's
  function, so it is only there to make the definition structural.
* `fill` enters every node of a term, children first, each shared object
  once, and adds its translation and type to the memo: by then the nodes that
  one level of `__eo_to_smt` looks at are all in it.
* The checks of `Cpc/CmdTranslation.lean` are run with each check of an
  argument decided from the memo: a step's runs Logos's per-rule table
  `__eo_translatable_rule_args` through its copy `ruleArgsOpen` (`cmdB`). Each
  is proven equal to Logos's, so the answer is Logos's:
  `kairos_check_translation_eq`.

Addresses are read with `withPtrAddr`, whose results here are all
subsingletons (a value with its proof, or a memo behind a `Squash`), as in
`Kairos/Runtime/Share.lean`.
-/
import Kairos.Translate.Copies
import Cpc.Api

namespace Kairos.Translate
open Eo Smtm

instance {α : Sort _} {a : α} : Subsingleton {x : α // x = a} :=
  ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ => Subtype.ext (h1.trans h2.symm)⟩

/-! ## The memo -/

/-- The key of a memo entry: addresses, and whether the entry is a term's
(`smt = false`) or a translated term's (`smt = true`). -/
structure PKey where
  a : USize
  b : USize
  smt : Bool
  deriving DecidableEq

/-- Nothing is proven of the hash. -/
instance : Hashable PKey :=
  ⟨fun k =>
    let h := (k.a.toUInt64 >>> 3) * 0x9E3779B97F4A7C15
    let h := (h ^^^ (k.b.toUInt64 >>> 3) ^^^ (if k.smt then 1 else 0)) * 0x9E3779B97F4A7C15
    h ^^^ (h >>> 32)⟩

/-- An entry of the memo: a term and its translation, or a translated term and
its type, each with the proof that it is Logos's. -/
inductive Entry where
  | term (t : Term) (r : SmtTerm) (h : r = __eo_to_smt t)
  | smt (s : SmtTerm) (T : SmtType) (h : T = __smtx_typeof s)
  /-- A term whose children are being filled. -/
  | pending

/-- One table for both kinds of entry, so that filling it updates it in place
(`insert` consumes it). -/
abbrev Memo := Std.HashMap PKey Entry

/-- `k` applied to the key of `t`: an application by the addresses of its two
sides, any other term by its own. -/
@[inline] def withKey {β : Sort _} [Subsingleton β] (t : Term) (k : PKey → β) : β :=
  match t with
  | .Apply f x =>
    withPtrAddr f (fun a => withPtrAddr x (fun b => k ⟨a, b, false⟩)
      (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
  | t => withPtrAddr t (fun a => k ⟨a, 0, false⟩) (fun _ _ => Subsingleton.elim _ _)

/-- `u` is `t`: for an application, its sides are the same objects; otherwise
it is the same object. (The comparison of values that `withPtrEq` asks for is
not reached: an entry keeps its term, and so the objects at its key's
addresses, alive.) -/
@[inline] def sameTerm (u t : Term) : Bool :=
  match u, t with
  | .Apply f' x', .Apply f x =>
    withPtrEq f' f (fun _ => decide (f' = f)) (fun h => by simp [h]) &&
      withPtrEq x' x (fun _ => decide (x' = x)) (fun h => by simp [h])
  | u, t => withPtrEq u t (fun _ => decide (u = t)) (fun h => by simp [h])

theorem sameTerm_eq {u t : Term} (h : sameTerm u t = true) : u = t := by
  unfold sameTerm at h
  split at h
  · simp only [withPtrEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, h.2]
  · simpa [withPtrEq] using h

/-- The translation of `t` from the memo, or `miss`. -/
@[inline] def findT (m : @& Memo) (t : Term) (miss : Unit → {r // r = __eo_to_smt t}) :
    {r // r = __eo_to_smt t} :=
  withKey t fun k =>
    match m[k]? with
    | some (.term u r h) => if hu : sameTerm u t then ⟨r, by rw [h, sameTerm_eq hu]⟩ else miss ()
    | _ => miss ()

/-- The type of `s` from the memo, or `miss`. -/
@[inline] def findY (m : @& Memo) (s : SmtTerm) (miss : Unit → {T // T = __smtx_typeof s}) :
    {T // T = __smtx_typeof s} :=
  withPtrAddr s (fun a =>
    match m[(⟨a, a, true⟩ : PKey)]? with
    | some (.smt s' T h) =>
      if hs : withPtrEq s' s (fun _ => decide (s' = s)) (fun h => by simp [h]) = true then
        have hs' : s' = s := by simpa [withPtrEq] using hs
        ⟨T, by rw [h, hs']⟩
      else miss ()
    | _ => miss ())
    (fun _ _ => Subsingleton.elim _ _)

/-! ## Translation and typing through the memo -/

theorem val_fun1 {α β : Sort _} {g : α → β} (f : (a : α) → {b // b = g a}) :
    (fun a => (f a).1) = g := funext fun a => (f a).2

theorem val_fun2 {α β γ : Sort _} {g : α → β → γ} (f : (a : α) → (b : β) → {c // c = g a b}) :
    (fun a b => (f a b).1) = g := funext fun a => funext fun b => (f a b).2

theorem val_fun3 {α β γ δ : Sort _} {g : α → β → γ → δ}
    (f : (a : α) → (b : β) → (c : γ) → {d // d = g a b c}) :
    (fun a b c => (f a b c).1) = g :=
  funext fun a => funext fun b => funext fun c => (f a b c).2

mutual

/-- `__eo_to_smt t`, from the memo or by one level of it. -/
def toSmtF (m : @& Memo) : Nat → (t : Term) → {r // r = __eo_to_smt t}
  | 0, t => ⟨__eo_to_smt t, rfl⟩
  | n + 1, t => findT m t fun _ =>
    ⟨toSmtOpen (fun x => (toSmtF m n x).1) (fun s => (typeofF m n s).1)
        (fun x => (distinctF m n x).1) (fun x => (elemTypeF m n x).1)
        (fun a b c => (prependF m n a b c).1) t, by
      rw [val_fun1 (toSmtF m n), val_fun1 (typeofF m n), val_fun1 (distinctF m n),
        val_fun1 (elemTypeF m n), val_fun3 (prependF m n)]
      exact toSmtOpen.eq t⟩

/-- `__smtx_typeof s`, from the memo or by one level of it. -/
def typeofF (m : @& Memo) : Nat → (s : SmtTerm) → {T // T = __smtx_typeof s}
  | 0, s => ⟨__smtx_typeof s, rfl⟩
  | n + 1, s => findY m s fun _ =>
    ⟨typeofOpen (fun x => (typeofF m n x).1) (fun bs U => (bindingsF m n bs U).1) s, by
      rw [val_fun1 (typeofF m n), val_fun2 (bindingsF m n)]
      exact typeofOpen.eq s⟩

def bindingsF (m : @& Memo) : Nat → (bs : SmtBindings) → (U : SmtType) →
    {T // T = __smtx_typeof_bindings bs U}
  | 0, bs, U => ⟨__smtx_typeof_bindings bs U, rfl⟩
  | n + 1, bs, U =>
    ⟨bindingsOpen (fun x => (typeofF m n x).1) (fun bs U => (bindingsF m n bs U).1) bs U, by
      rw [val_fun1 (typeofF m n), val_fun2 (bindingsF m n)]
      exact bindingsOpen.eq bs U⟩

def distinctF (m : @& Memo) : Nat → (xs : Term) → {r // r = __eo_to_smt_distinct xs}
  | 0, xs => ⟨__eo_to_smt_distinct xs, rfl⟩
  | n + 1, xs =>
    ⟨distinctOpen (fun x => (toSmtF m n x).1) (fun s xs => (pairsF m n s xs).1)
        (fun x => (distinctF m n x).1) xs, by
      rw [val_fun1 (toSmtF m n), val_fun2 (pairsF m n), val_fun1 (distinctF m n)]
      exact distinctOpen.eq xs⟩

def pairsF (m : @& Memo) : Nat → (s : SmtTerm) → (xs : Term) →
    {r // r = __eo_to_smt_distinct_pairs s xs}
  | 0, s, xs => ⟨__eo_to_smt_distinct_pairs s xs, rfl⟩
  | n + 1, s, xs =>
    ⟨pairsOpen (fun x => (toSmtF m n x).1) (fun s xs => (pairsF m n s xs).1) s xs, by
      rw [val_fun1 (toSmtF m n), val_fun2 (pairsF m n)]
      exact pairsOpen.eq s xs⟩

def elemTypeF (m : @& Memo) : Nat → (xs : Term) → {T // T = __eo_to_smt_typed_list_elem_type xs}
  | 0, xs => ⟨__eo_to_smt_typed_list_elem_type xs, rfl⟩
  | n + 1, xs =>
    ⟨elemTypeOpen (fun x => (toSmtF m n x).1) (fun s => (typeofF m n s).1)
        (fun x => (elemTypeF m n x).1) xs, by
      rw [val_fun1 (toSmtF m n), val_fun1 (typeofF m n), val_fun1 (elemTypeF m n)]
      exact elemTypeOpen.eq xs⟩

def prependF (m : @& Memo) : Nat → (h : SmtTerm) → (hT : SmtType) → (tail : SmtTerm) →
    {r // r = __eo_to_smt_tuple_prepend h hT tail}
  | 0, h, hT, tail => ⟨__eo_to_smt_tuple_prepend h hT tail, rfl⟩
  | n + 1, h, hT, tail =>
    ⟨prependOpen (fun x => (typeofF m n x).1) h hT tail, by
      rw [val_fun1 (typeofF m n)]
      exact prependOpen.eq h hT tail⟩

end

/-- Fuel for a run of misses: more than any term can need. -/
-- not inlined: the literal is a bignum to the compiler, built again from its digits at each use
@[noinline] def fuel : Nat := 2 ^ 62

/-- The type of the translation of `t`. -/
@[inline] def tyOf (m : @& Memo) (t : Term) : {T // T = __smtx_typeof (__eo_to_smt t)} :=
  let r := toSmtF m fuel t
  let T := typeofF m fuel r.1
  ⟨T.1, by rw [T.2, r.2]⟩

/-! ## Filling the memo -/

/-! ### Typing the inside of a translation

One level of `__eo_to_smt` can build more than a node over memoized children:
`__eo_to_smt_quantifiers_skolemize` builds, for the `n`-th skolem, a tower of
`n` binders whose levels each hold the one below twice
(`bind [s := choice s (exists vs G)] G`). That is a DAG of size `n` but a tree
of size `2^n`, so it is typed node by node, children first, each shared object
once, before the translation is (`fillY`). Only the binders and applications
such towers are made of are entered; any other node is typed as a whole, its
children being translations already in the memo. -/

/-- Add the type of `s`, computed from `m`. -/
@[inline] def addY (m : Memo) (s : SmtTerm) : Squash Memo :=
  let T := typeofF m fuel s
  withPtrAddr s (fun a => Squash.mk (m.insert ⟨a, a, true⟩ (.smt s T.1 T.2)))
    (fun _ _ => Subsingleton.elim _ _)

/-- Unless `s` is in the memo already, mark it, fill its children (`kids`) and
add its type. -/
@[inline] def nodeY (s : SmtTerm) (kids : Squash Memo → Squash Memo) (M : Squash Memo) :
    Squash Memo :=
  M.lift fun m =>
    withPtrAddr s (fun a =>
      if m.contains ⟨a, a, true⟩ then Squash.mk m
      else (kids (Squash.mk (m.insert ⟨a, a, true⟩ .pending))).lift fun m' => addY m' s)
      (fun _ _ => Subsingleton.elim _ _)

mutual

/-- Type the binders and applications of `s`, children first, each shared
object once. -/
def fillY : SmtTerm → Squash Memo → Squash Memo
  | s@(.bind bs b), M => nodeY s (fun M => fillY b (fillB bs M)) M
  | s@(.choice _ _ x), M => nodeY s (fillY x) M
  | s@(.exists _ _ x), M => nodeY s (fillY x) M
  | s@(.forall _ _ x), M => nodeY s (fillY x) M
  | s@(.lam _ _ x), M => nodeY s (fillY x) M
  | s@(.not x), M => nodeY s (fillY x) M
  | s@(.Apply f x), M => nodeY s (fun M => fillY x (fillY f M)) M
  | _, M => M

/-- `fillY` on the bound terms. -/
def fillB : SmtBindings → Squash Memo → Squash Memo
  | .nil, M => M
  | .cons _ _ t bs, M => fillB bs (fillY t M)

end

/-- Add the translation of `t` and its type, computed from `m`. -/
@[inline] def add (m : Memo) (t : Term) : Squash Memo :=
  let r := toSmtF m fuel t
  (fillY r.1 (Squash.mk m)).lift fun m =>
    let T := typeofF m fuel r.1
    withKey t fun k =>
      withPtrAddr r.1 (fun a =>
        Squash.mk ((m.insert k (.term t r.1 r.2)).insert ⟨a, a, true⟩ (.smt r.1 T.1 T.2)))
        (fun _ _ => Subsingleton.elim _ _)

/-- Unless `t` is in the memo already, mark it, fill its children (`kids`) and
add it. (Marking it first also makes the memo flow into `insert`, so that Lean
takes it as owned, not borrowed, and every insert is in place.) -/
@[inline] def node (t : Term) (kids : Squash Memo → Squash Memo) (M : Squash Memo) :
    Squash Memo :=
  M.lift fun m =>
    withKey t fun k =>
      if m.contains k then Squash.mk m
      else (kids (Squash.mk (m.insert k .pending))).lift fun m' => add m' t

/-- Enter every node of `t` with term children, children first, each shared
object once, and add it to the memo. -/
def fill : Term → Squash Memo → Squash Memo
  | t@(.Apply f x), M => node t (fun M => fill x (fill f M)) M
  | t@(.UOp1 _ x), M => node t (fill x) M
  | t@(.UOp2 _ x y), M => node t (fun M => fill y (fill x M)) M
  | t@(.UOp3 _ x y z), M => node t (fun M => fill z (fill y (fill x M))) M
  | t@(.Var x y), M => node t (fun M => fill y (fill x M)) M
  | t@(.DtcAppType x y), M => node t (fun M => fill y (fill x M)) M
  | t@(.UConst _ x), M => node t (fill x) M
  | _, M => M

def fillArgs : CArgList → Squash Memo → Squash Memo
  | .nil, M => M
  | .cons a as, M => fillArgs as (fill a M)

/-- The terms whose translation `cmdTranslationOk` asks about. -/
def fillCmd : CCmd → Squash Memo → Squash Memo
  | .assume_push A, M => fill A M
  | .step _ args _, M => fillArgs args M
  | _, M => M

def fillCmds : CCmdList → Squash Memo → Squash Memo
  | .nil, M => M
  | .cons c cs, M => fillCmds cs (fillCmd c M)

def fillList : List Term → Squash Memo → Squash Memo
  | [], M => M
  | t :: ts, M => fillList ts (fill t M)

/-! ## Deciding the side conditions from the memo -/

section
variable (m : Memo)

def hasB (t : Term) : Bool := (tyOf m t).1 != SmtType.None

theorem hasB_iff (t : Term) : hasB m t = true ↔ eoHasSmtTranslation t := by
  simp [hasB, eoHasSmtTranslation, (tyOf m t).2]

def listB : Term → Bool
  | Term.__eo_List_nil => true
  | Term.Apply (Term.Apply Term.__eo_List_cons t) ts => hasB m t && listB ts
  | _ => false

theorem listB_iff (t : Term) : listB m t = true ↔ EoListAllHaveSmtTranslation t := by
  fun_induction listB m t <;> simp_all [EoListAllHaveSmtTranslation, hasB_iff]

def wfTermB (t : Term) : Bool :=
  let T := (tyOf m t).1; T != SmtType.None && __smtx_type_wf T

def wfElemB (t : Term) : Bool := __smtx_type_wf_component (tyOf m t).1

def argsB : CArgList → Bool
  | .nil => true
  | .cons a as => hasB m a && argsB as

/-- Each check of an argument, decided from the memo, is Logos's. -/
theorem hasB_eq : hasB m = __eo_translatable_term :=
  funext fun t => Bool.eq_iff_iff.mpr ((hasB_iff m t).trans (eo_translatable_term_eq_true t).symm)

theorem listB_eq : listB m = __eo_translatable_list :=
  funext fun t => Bool.eq_iff_iff.mpr ((listB_iff m t).trans (eo_translatable_list_eq_true t).symm)

theorem wfTermB_eq : wfTermB m = __eo_translatable_wf_term := by
  funext t
  apply Bool.eq_iff_iff.mpr
  simp [wfTermB, eo_translatable_wf_term_eq_true, eoHasSmtTranslation, (tyOf m t).2]

theorem wfElemB_eq : wfElemB m = __eo_translatable_wf_elem := by
  funext t
  apply Bool.eq_iff_iff.mpr
  simp [wfElemB, eo_translatable_wf_elem_eq_true, (tyOf m t).2]

theorem argsB_eq : argsB m = __eo_translatable_args := by
  funext as
  apply Bool.eq_iff_iff.mpr
  rw [cArgListTranslationOk_iff]
  induction as with
  | nil => simp [argsB, cArgListTranslationOk]
  | cons a as ih => simp [argsB, cArgListTranslationOk, hasB_iff, ih]

/-- `__eo_translatable_cmd`, with Logos's per-rule table (`ruleArgsOpen`) run
on the checks of an argument decided from the memo. -/
def cmdB : CCmd → Bool
  | .assume_push A => hasB m A
  | .step r args _ =>
    ruleArgsOpen (hasB m) (listB m) (wfTermB m) (wfElemB m) (argsB m) r args
  | _ => true

theorem cmdB_eq (c : CCmd) : cmdB m c = decide (cmdTranslationOk c) := by
  have h : cmdB m c = __eo_translatable_cmd c := by
    cases c <;>
      simp only [cmdB, hasB_eq, listB_eq, wfTermB_eq, wfElemB_eq, argsB_eq, ruleArgsOpen.eq] <;>
      rfl
  simp [h, cmdTranslationOk]

/-- `CmdListTranslationOk`, one command after the other (a loop). -/
def cmdsB : CCmdList → Bool
  | .nil => true
  | .cons c cs => cmdB m c && cmdsB cs

theorem cmdsB_eq (cs : CCmdList) : cmdsB m cs = decide (CmdListTranslationOk cs) := by
  induction cs with
  | nil => simp [cmdsB, decide_eq_true CmdListTranslationOk.nil]
  | cons c cs ih =>
    have hc := cmdB_eq m c
    simp only [cmdsB, ih, hc]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => CmdListTranslationOk.cons c cs h.1 h.2,
      fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩

end

/-! ## The check -/

/-- Logos's two translation checks, decided from a memo of the terms they ask
about, with the proof that the answer is Logos's. -/
def checkTranslation (assums : List Term) (cmds : CCmdList) :
    {b // b = (logos_check_translatableAssumptionList assums &&
      logos_check_cmdListTranslationOk cmds)} :=
  (fillCmds cmds (fillList assums (Squash.mk {}))).lift fun m =>
    ⟨assums.all (hasB m) && cmdsB m cmds, by
      unfold logos_check_translatableAssumptionList logos_check_cmdListTranslationOk
      have h : hasB m = fun A => decide (eoHasSmtTranslation A) :=
        funext fun A => Bool.eq_iff_iff.mpr ((hasB_iff m A).trans decide_eq_true_iff.symm)
      rw [h, cmdsB_eq]⟩

/-- Logos's two translation checks (`kairos_check_translation_eq`). -/
def kairos_check_translation (assums : List Term) (cmds : CCmdList) : Bool :=
  (checkTranslation assums cmds).1

theorem kairos_check_translation_eq (assums : List Term) (cmds : CCmdList) :
    kairos_check_translation assums cmds =
      (logos_check_translatableAssumptionList assums && logos_check_cmdListTranslationOk cmds) :=
  (checkTranslation assums cmds).2

/-! ## The check against a reference input

With a reference input, the conclusion is about its assertions rather than the
proof's assumptions, so each assertion must translate to a Boolean SMT term:
Logos's soundness theorem, which is about the assumptions, says nothing about
an assertion the proof does not assume, and a conjunction with a conjunct of
another sort is not `false` in any model. The proof's assumptions and commands
are checked as without a reference, for Logos's theorem. -/

/-- Every assertion translates to a Boolean SMT term, and Logos's two
translation checks, decided from one memo of the terms they ask about. -/
def checkReferenceTranslation (assertions assums : List Term) (cmds : CCmdList) :
    {b // b = (assertions.all (fun a => __smtx_typeof (__eo_to_smt a) == SmtType.Bool) &&
      logos_check_translatableAssumptionList assums &&
      logos_check_cmdListTranslationOk cmds)} :=
  (fillCmds cmds (fillList assums (fillList assertions (Squash.mk {})))).lift fun m =>
    ⟨assertions.all (fun a => (tyOf m a).1 == SmtType.Bool) && assums.all (hasB m) &&
        cmdsB m cmds, by
      unfold logos_check_translatableAssumptionList logos_check_cmdListTranslationOk
      have hy : (fun a => (tyOf m a).1 == SmtType.Bool) =
          fun a => __smtx_typeof (__eo_to_smt a) == SmtType.Bool :=
        funext fun a => by rw [(tyOf m a).2]
      have h : hasB m = fun A => decide (eoHasSmtTranslation A) :=
        funext fun A => Bool.eq_iff_iff.mpr ((hasB_iff m A).trans decide_eq_true_iff.symm)
      rw [hy, h, cmdsB_eq]⟩

/-- `checkReferenceTranslation`'s answer (`kairos_check_reference_translation_eq`). -/
def kairos_check_reference_translation (assertions assums : List Term) (cmds : CCmdList) :
    Bool :=
  (checkReferenceTranslation assertions assums cmds).1

theorem kairos_check_reference_translation_eq (assertions assums : List Term)
    (cmds : CCmdList) :
    kairos_check_reference_translation assertions assums cmds =
      (assertions.all (fun a => __smtx_typeof (__eo_to_smt a) == SmtType.Bool) &&
        logos_check_translatableAssumptionList assums &&
        logos_check_cmdListTranslationOk cmds) :=
  (checkReferenceTranslation assertions assums cmds).2

end Kairos.Translate
