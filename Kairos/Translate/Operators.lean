module

public import Kairos.Translate.Binders
public import Kairos.Translate.Datatypes
public import Kairos.Translate.Distinct
import all Kairos.Translate.Copies
public meta import Kairos.Translate.Derive
import all Cpc.SmtEval
import all Cpc.SmtTranslate
import all Cpc.SmtTyping

public section

namespace Kairos.Translate.Direct
open Eo Smtm SmtEval

theorem folded (t : Term) :
    summary (toSmtOpen __eo_to_smt __smtx_typeof __eo_to_smt_distinct
        __eo_to_smt_typed_list_elem_type __eo_to_smt_tuple_prepend t) = val t := by
  rw [toSmtOpen.eq]
  rfl

theorem distinct_val (x : Term) :
    Value.plain (native_ite (native_Teq (__eo_to_smt_typed_list_elem_type x) .None)
      .None .Bool) = val (.Apply (.UOp .distinct) x) := by
  rw [typeof_toSmt_distinct]
  unfold val
  rw [← toSmtOpen.eq]
  change Value.plain (__smtx_typeof (native_ite _ _ (__eo_to_smt_distinct x))) =
    summary (native_ite _ _ (__eo_to_smt_distinct x))
  unfold native_ite
  split
  · rfl
  · unfold __eo_to_smt_distinct
    split <;> rfl

def unary (op : UserOp) :
    { f : Value → SmtType → SmtType → Value //
      ∀ x, f (val (.UOp op)) (ty x) (__eo_to_smt_typed_list_elem_type x) =
        val (.Apply (.UOp op) x) } := by
  cases op
  case distinct => exact ⟨fun _ _ t => .plain (native_ite (native_Teq t .None) .None .Bool), distinct_val⟩
  case _at_bvsize =>
    refine ⟨fun _ t _ => .plain (native_ite (native_zleq 0 (__eo_to_smt_bv_size t)) .Int .None), ?_⟩
    intro x
    exact guarded _ (s := ._at_purify (.Numeral (__eo_to_smt_bv_size (ty x)))) rfl
  all_goals derive_type folded

def binary (op : UserOp) :
    { f : Value → SmtType → SmtType → Value → Binders → Value //
      ∀ x y, f (val (.Apply (.UOp op) x)) (ty x) (ty y) (val y) (binders x) =
        val (.Apply (.Apply (.UOp op) x) y) } := by
  cases op
  case «exists» => exact ⟨fun _ _ t _ vs => .plain (vs.quantify false t), exists_val⟩
  case «forall» => exact ⟨fun _ _ t _ vs => .plain (vs.quantify true t), forall_val⟩
  case lambda => exact ⟨fun _ _ _ _ _ => .plain .None, lambda_val⟩
  case tuple => exact ⟨fun _ h t _ _ => .plain (prepend h t), fun _ _ => prepend_eq _ _⟩
  case re_concat =>
    exact ⟨fun _ a b r _ => .concat (native_ite (native_Teq a .RegLan)
      (native_ite (native_Teq b .RegLan) .RegLan .None) .None) a r, fun _ _ => rfl⟩
  case _at_array_deq_diff =>
    refine ⟨fun _ a b _ _ => .plain (match a, b with
      | .Map .., .Map .. => __smtx_typeof_map_diff a b
      | _, _ => .None), ?_⟩
    intro x y
    dsimp only
    change _ = summary (__eo_to_smt_array_deq_diff (__eo_to_smt x) (ty x) (__eo_to_smt y) (ty y))
    split
    · rename_i ha hb
      rw [show __eo_to_smt_array_deq_diff (__eo_to_smt x) (ty x) (__eo_to_smt y) (ty y) =
          .map_diff (__eo_to_smt x) (__eo_to_smt y) by rw [ha, hb]; rfl]
      rfl
    · rw [__eo_to_smt_array_deq_diff] <;> first | rfl | assumption
  case _at_sets_deq_diff =>
    refine ⟨fun _ a b _ _ => .plain (match a, b with
      | .Set .., .Set .. => __smtx_typeof_map_diff a b
      | _, _ => .None), ?_⟩
    intro x y
    dsimp only
    change _ = summary (__eo_to_smt_sets_deq_diff (__eo_to_smt x) (ty x) (__eo_to_smt y) (ty y))
    split
    · rename_i ha hb
      rw [show __eo_to_smt_sets_deq_diff (__eo_to_smt x) (ty x) (__eo_to_smt y) (ty y) =
          .map_diff (__eo_to_smt x) (__eo_to_smt y) by rw [ha, hb]; rfl]
      rfl
    · rw [__eo_to_smt_sets_deq_diff] <;> first | rfl | assumption
  all_goals derive_type folded

def ternary (op : UserOp) :
    { f : Value → SmtType → SmtType → SmtType → Value //
      ∀ x y z, f (val (.Apply (.Apply (.UOp op) x) y)) (ty x) (ty y) (ty z) =
        val (.Apply (.Apply (.Apply (.UOp op) x) y) z) } := by
  cases op <;> derive_type folded

def quaternary (op : UserOp) :
    { f : Value → SmtType → SmtType → SmtType → SmtType → Value //
      ∀ w x y z, f (val (.Apply (.Apply (.Apply (.UOp op) w) x) y)) (ty w) (ty x) (ty y) (ty z) =
        val (.Apply (.Apply (.Apply (.Apply (.UOp op) w) x) y) z) } := by
  cases op <;> derive_type folded

end Kairos.Translate.Direct
