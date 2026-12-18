module

public import Cpc.SmtTranslate
import all Cpc.SmtEval
import all Cpc.SmtSyntax
import all Cpc.SmtTyping
import all Cpc.SmtTranslate

public section

namespace Kairos.Translate
open Eo Smtm SmtEval

/-! ## The type of a `distinct`

Logos translates `distinct` over `n` terms to the conjunction of its
`n * (n - 1) / 2` disequalities. Its type depends only on the type of the
elements, so it is read off that: each Verus problem asserts one `distinct` of
all its fuel constants, up to thousands of them. -/

theorem typeof_pairs {s : SmtTerm} {T : SmtType} (hs : __smtx_typeof s = T) (hT : T ≠ .None)
    (xs : Term) (h : __eo_to_smt_typed_list_elem_type xs = T) :
    __smtx_typeof (__eo_to_smt_distinct_pairs s xs) = .Bool := by
  unfold __eo_to_smt_typed_list_elem_type at h
  split at h
  · simp [__eo_to_smt_distinct_pairs, __smtx_typeof]
  · rename_i x xs
    by_cases he : __smtx_typeof (__eo_to_smt x) = __eo_to_smt_typed_list_elem_type xs
    · replace h := by simpa only [native_ite, native_Teq, decide_eq_true he, ite_true] using h
      have ih := typeof_pairs hs hT xs (he.symm.trans h)
      simp [__eo_to_smt_distinct_pairs, __smtx_typeof, __smtx_typeof_eq, __smtx_typeof_guard,
        native_ite, native_Teq, hs, h, hT, ih]
    · replace h := by simpa only [native_ite, native_Teq, decide_eq_false he] using h
      exact absurd h.symm hT
  · exact absurd h.symm hT
termination_by sizeOf xs

theorem typeof_distinct (xs : Term) (h : __eo_to_smt_typed_list_elem_type xs ≠ .None) :
    __smtx_typeof (__eo_to_smt_distinct xs) = .Bool := by
  unfold __eo_to_smt_typed_list_elem_type at h
  split at h
  · simp [__eo_to_smt_distinct, __smtx_typeof]
  · rename_i x xs
    by_cases he : __smtx_typeof (__eo_to_smt x) = __eo_to_smt_typed_list_elem_type xs
    · replace h := by simpa only [native_ite, native_Teq, decide_eq_true he, ite_true] using h
      simp [__eo_to_smt_distinct, __smtx_typeof, native_ite, native_Teq,
        typeof_pairs rfl h xs he.symm, typeof_distinct xs (he ▸ h)]
    · replace h := by simpa only [native_ite, native_Teq, decide_eq_false he] using h
      exact absurd rfl h
  · exact absurd rfl h
termination_by sizeOf xs

/-- The type of a `distinct`, from the type of its elements. -/
theorem typeof_toSmt_distinct (xs : Term) :
    native_ite (native_Teq (__eo_to_smt_typed_list_elem_type xs) .None) SmtType.None SmtType.Bool =
      __smtx_typeof (__eo_to_smt (.Apply (.UOp .distinct) xs)) := by
  show _ = __smtx_typeof (native_ite (native_Teq (__eo_to_smt_typed_list_elem_type xs) .None)
    SmtTerm.None (__eo_to_smt_distinct xs))
  by_cases h : __eo_to_smt_typed_list_elem_type xs = SmtType.None
  · simp [h, native_ite, native_Teq, __smtx_typeof]
  · simp [h, native_ite, native_Teq, typeof_distinct xs h]

end Kairos.Translate
