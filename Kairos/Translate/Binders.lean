module

public import Kairos.Translate.Value
import all Kairos.Translate.Copies
import all Cpc.SmtEval
import all Cpc.SmtTranslate
import all Cpc.SmtTyping

@[expose] public section

namespace Kairos.Translate.Direct
open Eo Smtm SmtEval

/-- A list may be malformed even if all of its elements translate. Keep the
prefix of variable sorts, including a possible invalid tail. -/
inductive Binders where
  | nil
  | cons (T : SmtType) (rest : Binders)
  | invalid

def Binders.add (v : Option SmtType) (rest : Binders) : Binders :=
  match v with
  | some T => .cons T rest
  | none => .invalid

noncomputable def varSort : Term → Option SmtType
  | .Var (.String _) T => some (__eo_to_smt_type T)
  | _ => none

noncomputable def binders : Term → Binders
  | .__eo_List_nil => .nil
  | .Apply (.Apply .__eo_List_cons v) vs => .add (varSort v) (binders vs)
  | _ => .invalid

def negType (T : SmtType) := native_ite (native_Teq T .Bool) SmtType.Bool .None

def Binders.existsType (body : SmtType) : Binders → SmtType
  | .nil => body
  | .cons T vs => native_ite (native_Teq (vs.existsType body) .Bool)
      (__smtx_typeof_guard_wf T .Bool) .None
  | .invalid => .None

def Binders.quantify (vs : Binders) (universal : Bool) (body : SmtType) : SmtType :=
  match vs with
  | .nil => .None
  | _ => if universal then negType (vs.existsType (negType body)) else vs.existsType body

/-- Each choice is typed in the context of the preceding choices. -/
def Binders.skolem : Binders → SmtType → Nat → SmtType
  | .cons T vs, body, n =>
    let choice := native_ite (native_Teq (vs.existsType body) .Bool)
      (__smtx_typeof_guard_wf T T) .None
    match n with
    | 0 => choice
    | k + 1 => vs.skolem (native_ite (native_Teq choice T) (__smtx_typeof_guard_wf T body) .None) k
  | _, _, _ => .None

theorem exists_type (xs : Term) (b : SmtTerm) :
    (binders xs).existsType (__smtx_typeof b) = __smtx_typeof (__eo_to_smt_exists xs b) := by
  unfold binders
  split
  · rfl
  · rename_i v vs
    have ih := exists_type vs b
    cases v <;> try rfl
    rename_i s _
    cases s <;> try rfl
    simp only [varSort, Binders.add, Binders.existsType, ih]
    rfl
  · rw [__eo_to_smt_exists]
    rfl
    · assumption
    · rename_i h; exact fun _ _ _ e => h _ _ e
termination_by sizeOf xs

theorem skolem_type (xs : Term) (b : SmtTerm) (n : Nat) :
    Value.plain ((binders xs).skolem (__smtx_typeof b) n) =
      summary (__eo_to_smt_quantifiers_skolemize xs b n) := by
  unfold binders
  split
  · cases n <;> rfl
  · rename_i v vs
    cases v <;> first | (cases n <;> rfl) | (rename_i s _; cases s <;> try (cases n <;> rfl))
    rename_i T s
    cases n with
    | zero =>
      simp only [varSort, Binders.add, Binders.skolem, exists_type]
      rfl
    | succ n =>
      simp only [varSort, Binders.add, Binders.skolem, exists_type]
      exact skolem_type vs (.bind (.cons s (__eo_to_smt_type T)
        (.choice s (__eo_to_smt_type T) (__eo_to_smt_exists vs b)) .nil) b) n
  · rw [__eo_to_smt_quantifiers_skolemize]
    rfl
    · rename_i h; exact fun _ _ _ e _ => h _ _ e
    · rename_i h; exact fun _ _ _ _ e _ => h _ _ e
termination_by sizeOf xs

theorem exists_val (xs y : Term) :
    Value.plain ((binders xs).quantify false (ty y)) =
      val (.Apply (.Apply (.UOp .exists) xs) y) := by
  have h := exists_type xs (__eo_to_smt y)
  unfold val
  rw [← toSmtOpen.eq]
  cases xs <;> try rfl
  rename_i f x
  cases f <;> try rfl
  rename_i g v
  cases g <;> try rfl
  cases v <;> try rfl
  rename_i s T
  cases s <;> try rfl
  exact congrArg Value.plain h

theorem forall_val (xs y : Term) :
    Value.plain ((binders xs).quantify true (ty y)) =
      val (.Apply (.Apply (.UOp .forall) xs) y) := by
  have h := exists_type xs (.not (__eo_to_smt y))
  unfold val
  rw [← toSmtOpen.eq]
  cases xs <;> try rfl
  rename_i f x
  cases f <;> try rfl
  rename_i g v
  cases g <;> try rfl
  cases v <;> try rfl
  rename_i s T
  cases s <;> try rfl
  exact congrArg (fun T => Value.plain (negType T)) h

theorem lambda_val (xs y : Term) :
    Value.plain .None = val (.Apply (.Apply (.UOp .lambda) xs) y) := by
  unfold val
  rw [← toSmtOpen.eq]
  cases xs <;> try rfl
  rename_i f x
  cases f <;> try rfl
  rename_i g v
  cases g <;> try rfl
  cases v <;> try rfl
  rename_i s T
  cases s <;> try rfl
  cases h : __smtx_type_wf_component (__eo_to_smt_type T) <;>
    simp [toSmtOpen, __eo_to_smt_lambda_curry, native_ite, h] <;> rfl

end Kairos.Translate.Direct
