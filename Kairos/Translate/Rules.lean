module

public import Kairos.Translate.Store
import all Kairos.Translate.Copies

@[expose] public section

namespace Kairos.Translate.Direct
open Eo Smtm SmtEval

inductive Kind where
  | term | list | sort | wfTerm | wfElem

-- An explicit list checks both the arity and each argument's role. The
-- default accepts any number of translatable terms.
derive_rules kinds for Kind through 6

def has (ts : Table) (i : Id) : Bool := (get ts i).type != SmtType.None

def test (ts : Table) (i : Id) : Kind → Bool
  | .term => has ts i
  | .list => (get ts i).list
  | .sort => __smtx_type_wf (get ts i).sort
  | .wfTerm => has ts i && __smtx_type_wf (get ts i).type
  | .wfElem => __smtx_type_wf_component (get ts i).type

def args (ts : Table) : KArgList → Bool
  | .nil => true
  | .cons i rest => has ts i && args ts rest

def fixed (ts : Table) : List Kind → KArgList → Bool
  | [], .nil => true
  | k :: ks, .cons i rest => test ts i k && fixed ts ks rest
  | _, _ => false

def cmd (ts : Table) : KCmd → Bool
  | .assume_push i => has ts i
  | .step r a _ => match kinds r with
    | none => args ts a
    | some ks => fixed ts ks a
  | _ => true

def cmds (ts : Table) : KCmdList → Bool
  | .nil => true
  | .cons c cs => cmd ts c && cmds ts cs

def check (σ : Store) (refs assums : List Id) (cs : KCmdList) : Bool :=
  let ts := table σ
  refs.all (fun i => (get ts i).type == SmtType.Bool) &&
    assums.all (has ts) && cmds ts cs

end Kairos.Translate.Direct
