import Kairos.Translate.Indexed

namespace Kairos.Translate.Direct
open Eo Smtm SmtEval

theorem update_fields (s dd i j t u n) :
    let acc := __eo_to_smt_updater_rec (.DtSel s dd i j) n t u (.DtCons s dd i)
    ∀ x, (summary acc).apply x =
      __smtx_typeof_apply (updateFields s dd i j (__smtx_typeof t) (__smtx_typeof u) n) x := by
  induction n with
  | zero => intro _ x; rfl
  | succ n ih =>
    dsimp only
    intro x
    rw [__eo_to_smt_updater_rec, ← apply_summary, ih, updateFields]
    cases native_nateq j n <;> rfl

theorem update_type (s dd i j t u n) :
    updateFields s dd i j (__smtx_typeof t) (__smtx_typeof u) n =
      __smtx_typeof (__eo_to_smt_updater_rec (.DtSel s dd i j) n t u (.DtCons s dd i)) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [__eo_to_smt_updater_rec, ← type_summary (.Apply ..), ← apply_summary, update_fields, updateFields]
    cases native_nateq j n <;> rfl

theorem update_eq (sel t u) :
    Value.plain (update (summary sel) (__smtx_typeof t) (__smtx_typeof u)) =
      summary (__eo_to_smt_updater sel t u) := by
  cases sel <;> try rfl
  rename_i s dd i j
  rw [__eo_to_smt_updater]
  simp only [summary, update, update_type]
  have h (a b : Nat) : native_zlt (native_nat_to_int a) (native_nat_to_int b) = decide (a < b) := by
    apply Bool.eq_iff_iff.mpr
    simp [native_zlt, native_nat_to_int]
  rw [h]
  split <;> rename_i he <;> simp [he, native_ite] <;> rfl

theorem tuple_select_eq (i x) :
    Value.plain (tupleSelect (__smtx_typeof x) (summary i).index) =
      summary (__eo_to_smt_tuple_select (__smtx_typeof x) i x) := by
  generalize h : __smtx_typeof x = T
  cases T <;> try rfl
  rename_i s dd
  cases dd <;> try rfl
  rename_i s' d dd
  cases dd <;> try rfl
  cases i <;> try rfl
  rename_i n
  apply guarded
  rw [← apply_summary, h]
  rfl

theorem tuple_update_eq (i x y) :
    Value.plain (tupleUpdate (__smtx_typeof x) (summary i).index (__smtx_typeof y)) =
      summary (__eo_to_smt_tuple_update (__smtx_typeof x) i x y) := by
  generalize h : __smtx_typeof x = T
  cases T <;> try rfl
  rename_i s dd
  cases dd <;> try rfl
  rename_i s' d dd
  cases dd <;> try rfl
  cases i <;> try rfl
  rename_i n
  apply guarded
  rw [← update_eq, h]
  rfl

theorem indexed_ok (o i x) :
    indexed o (val (.UOp1 o i)) (val i) (ty x) = val (.Apply (.UOp1 o i) x) := by
  cases o
  case tuple_select => exact tuple_select_eq _ _
  case seq_empty | set_empty | update | tuple_update => exact generic _ _ rfl
  all_goals
    unfold val ty
    rw [← toSmtOpen.eq (.Apply ..)]
    simp only [toSmtOpen]
    generalize __eo_to_smt i = s
    cases s <;> try rfl
    all_goals simp only [summary, __smtx_typeof]; cases __smtx_typeof (__eo_to_smt x) <;> rfl

theorem indexed₂_ok (o i j x) :
    indexed₂ o (val (.UOp2 o i j)) (val i) (val j) (ty x) = val (.Apply (.UOp2 o i j) x) := by
  cases o
  case _at_const | _at_quantifiers_skolemize => exact generic _ _ rfl
  all_goals
    unfold val ty
    rw [← toSmtOpen.eq (.Apply ..)]
    simp only [toSmtOpen]
    generalize __eo_to_smt i = s
    generalize __eo_to_smt j = t
    cases s <;> try rfl
    cases t <;> try rfl
    simp only [summary, __smtx_typeof]
    cases __smtx_typeof (__eo_to_smt x) <;> rfl

theorem indexedBinary_ok (o i x y) :
    indexedBinary o (val (.Apply (.UOp1 o i) x)) (val i) (ty x) (ty y) =
      val (.Apply (.Apply (.UOp1 o i) x) y) := by
  cases o
  case update => exact update_eq _ _ _
  case tuple_update => exact tuple_update_eq _ _ _
  all_goals exact generic _ _ rfl

theorem reComponent_eq (s r : SmtTerm) (n : Nat) :
    Value.plain (reComponent (__smtx_typeof s) (summary r) n) =
      summary (__eo_to_smt_re_unfold_pos_component s r n) := by
  induction n generalizing s r with
  | zero =>
    cases r <;> try rfl
    simp only [summary, reComponent, type_summary]
    rfl
  | succ n ih =>
    cases r <;> try rfl
    rename_i a b
    simp only [summary, reComponent, type_summary]
    let i := SmtTerm.str_indexof_re_split s a b
    exact ih (.str_substr s i (.neg (.str_len s) i)) b

end Kairos.Translate.Direct
