/-
Proofs of the native datatype helpers (`Kairos/Runtime/Datatypes.lean`): each
computes Logos's function. They are stated against Logos's definitions, so a
change to those breaks this file, not the checker.
-/
import Kairos.Runtime.Datatypes
import KairosVerification.Runtime.Lists

namespace Kairos.Native
open Eo SmtEval

variable {sem : Sem}

theorem dtSelReturn_sim {σ : Store} (hI : Inv sem σ) :
    ∀ (d : Datatype) (n m : Nat),
      Sim sem σ (dtSelReturn d n m) (__eo_typeof_dt_sel_return d n m)
  | .sum (.cons T _) _, 0, 0 => by
    simp only [dtSelReturn, __eo_typeof_dt_sel_return]; exact internTerm_sim T hI
  | .sum (.cons _ c) d, 0, m + 1 => by
    simp only [dtSelReturn, __eo_typeof_dt_sel_return]; exact dtSelReturn_sim hI (.sum c d) 0 m
  | .sum _ d, n + 1, m => by
    simp only [dtSelReturn, __eo_typeof_dt_sel_return]; exact dtSelReturn_sim hI d n m
  | .sum .unit _, 0, _ => by
    simp only [dtSelReturn, __eo_typeof_dt_sel_return]; exact Sim.stuck hI
  | .null, _, _ => by
    simp only [dtSelReturn, __eo_typeof_dt_sel_return]; exact Sim.stuck hI

theorem dtConsTypeR_sim {t : Id} {T : Term} (hT : T ≠ .Stuck) :
    ∀ (d : Datatype) (n : Nat) {σ : Store}, Inv sem σ → t < σ.size → σ.decode t = T →
      Sim sem σ (dtConsTypeR t d n) (__eo_typeof_dt_cons_rec T d n)
  | .sum .unit _, 0, σ, hI, ht, hd => by
    simp only [dtConsTypeR, __eo_typeof_dt_cons_rec]; exact Sim.pure hI ht hd
  | .sum (.cons U c) d, 0, σ, hI, ht, hd => by
    simp only [dtConsTypeR, __eo_typeof_dt_cons_rec]
    refine Sim.step (Ctx.arg ht (Ctx.nil σ)) (internTerm_sim U hI) fun u σ1 hI1 hΓ1 => ?_
    refine Sim.step hΓ1 (dtConsTypeR_sim hT (.sum c d) 0 hI1
      (hΓ1.valid (.tail _ (.head _))) ((hΓ1.dec (.tail _ (.head _))).trans hd)) fun r σ2 hI2 hΓ2 => ?_
    exact intern_DtcAppType hI2 hΓ2 (.tail _ (.head _)) (.head _)
  | .sum _ d, n + 1, σ, hI, ht, hd => by
    simp only [dtConsTypeR, __eo_typeof_dt_cons_rec]; exact dtConsTypeR_sim hT d n hI ht hd
  | .null, _, σ, hI, ht, hd => by
    simp only [dtConsTypeR, __eo_typeof_dt_cons_rec]; exact Sim.stuck hI

theorem dtConsType_sim {σ : Store} (hI : Inv sem σ) {t : Id} (ht : t < σ.size) (d : Datatype)
    (n : Nat) : Sim sem σ (dtConsType t d n) (__eo_typeof_dt_cons_rec (σ.decode t) d n) := by
  unfold dtConsType
  by_cases h0 : t = 0
  · simp only [h0, ↓reduceIte, decode_zero hI, __eo_typeof_dt_cons_rec]; exact Sim.stuck hI
  · simp only [h0, ↓reduceIte]
    exact dtConsTypeR_sim (ns hI ht h0) d n hI ht rfl

theorem dtConstructors_sim (s : native_String) (dd : DatatypeDecl) :
    ∀ (d : Datatype) (i : Nat) {σ : Store}, Inv sem σ →
      Sim sem σ (dtConstructors s dd d i) (__eo_datatype_constructors_rec s dd d i)
  | .sum _ d2, i, σ, hI => by
    simp only [dtConstructors, __eo_datatype_constructors_rec]
    refine Sim.step (Ctx.nil σ) (intern_leaf hI rfl) fun k σ1 hI1 hΓ1 => ?_
    refine Sim.step hΓ1 (intern_leaf hI1 rfl) fun c σ2 hI2 hΓ2 => ?_
    refine Sim.step hΓ2 (intern_Apply hI2 hΓ2 (.tail _ (.head _)) (.head _)) fun h σ3 hI3 hΓ3 => ?_
    refine Sim.step hΓ3 (dtConstructors_sim s dd d2 (i + 1) hI3) fun r σ4 hI4 hΓ4 => ?_
    have e := mkApply_sim hI4 (hΓ4.valid (.tail _ (.head _))) (hΓ4.valid (.head _))
    rwa [hΓ4.dec (.tail _ (.head _)), hΓ4.dec (.head _)] at e
  | .null, i, σ, hI => by
    simp only [dtConstructors, __eo_datatype_constructors_rec]; exact intern_leaf hI rfl

theorem dtSelectors_sim (s : native_String) (dd : DatatypeDecl) (n : Nat) :
    ∀ (d : Datatype) (ci ai : Nat) {σ : Store}, Inv sem σ →
      Sim sem σ (dtSelectors s dd n d ci ai) (__eo_datatype_cons_selectors_rec s dd n d ci ai)
  | .sum .unit _, 0, _, σ, hI => by
    simp only [dtSelectors, __eo_datatype_cons_selectors_rec]; exact intern_leaf hI rfl
  | .sum (.cons _ c) d2, 0, ai, σ, hI => by
    simp only [dtSelectors, __eo_datatype_cons_selectors_rec]
    refine Sim.step (Ctx.nil σ) (intern_leaf hI rfl) fun k σ1 hI1 hΓ1 => ?_
    refine Sim.step hΓ1 (intern_leaf hI1 rfl) fun x σ2 hI2 hΓ2 => ?_
    refine Sim.step hΓ2 (intern_Apply hI2 hΓ2 (.tail _ (.head _)) (.head _)) fun h σ3 hI3 hΓ3 => ?_
    refine Sim.step hΓ3 (dtSelectors_sim s dd n (.sum c d2) 0 (ai + 1) hI3) fun r σ4 hI4 hΓ4 => ?_
    have e := mkApply_sim hI4 (hΓ4.valid (.tail _ (.head _))) (hΓ4.valid (.head _))
    rwa [hΓ4.dec (.tail _ (.head _)), hΓ4.dec (.head _)] at e
  | .sum _ d2, ci + 1, ai, σ, hI => by
    simp only [dtSelectors, __eo_datatype_cons_selectors_rec]
    exact dtSelectors_sim s dd n d2 ci ai hI
  | .null, _, _, σ, hI => by
    simp only [dtSelectors, __eo_datatype_cons_selectors_rec]; exact Sim.stuck hI

end Kairos.Native
