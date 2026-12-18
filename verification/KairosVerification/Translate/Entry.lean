import Kairos.Translate.Store
import Kairos.Translate.Check

namespace Kairos.Translate.Direct
open Eo Smtm SmtEval

noncomputable def extra : Term → Extra
  | .String _ => .string
  | .Numeral n => .numeral n
  | .Var (.String _) T => .var (__eo_to_smt_type T)
  | .__eo_List_nil => .list true .nil
  | t@(.Apply (.Apply .__eo_List_cons _) _) => .list (listB {} t) (binders t)
  | t@(.Apply (.UOp ._at__at_TypedList_nil) _) => .elements (__eo_to_smt_typed_list_elem_type t)
  | t@(.Apply (.Apply (.UOp ._at__at_TypedList_cons) _) _) => .elements (__eo_to_smt_typed_list_elem_type t)
  | _ => .other

noncomputable def info (t : Term) : Info := ⟨val t, __eo_to_smt_type t, extra t⟩

noncomputable def head : Term → Head
  | .UOp o => .op o
  | .UOp1 o i => .idx o (val i)
  | .UOp2 o i j => .idx₂ o (val i) (val j)
  | .FunType => .funType
  | .__eo_List_cons => .cons
  | .Apply (.UOp o) x => .one o (info x)
  | .Apply (.UOp1 o i) x => .idxArg o (val i) (ty x)
  | .Apply .FunType x => .domain (__eo_to_smt_type x)
  | .Apply .__eo_List_cons x => .first (info x)
  | .Apply (.Apply (.UOp o) x) y => .two o (ty x) (ty y) (binders x)
  | .Apply (.Apply (.Apply (.UOp o) x) y) z => .three o (ty x) (ty y) (ty z)
  | _ => .other

noncomputable def spec (t : Term) : Entry := ⟨info t, head t⟩

theorem info_type (t) : (info t).type = ty t := type_val t

theorem info_var (t) : (info t).variableSort = varSort t := by
  unfold info
  unfold extra
  split <;> try rfl
  rw [varSort] <;> first | rfl | assumption

theorem info_vars (t) : (info t).vars = binders t := by
  unfold info
  unfold extra
  split <;> try rfl
  rw [binders] <;> first | rfl | assumption

theorem info_list (t) : (info t).list = listB {} t := by
  unfold info
  unfold extra
  split <;> try rfl
  rw [listB] <;> first | rfl | assumption

theorem info_elements (t) : (info t).elements = __eo_to_smt_typed_list_elem_type t := by
  unfold info
  unfold extra
  split <;> try rfl
  rw [__eo_to_smt_typed_list_elem_type] <;> first | rfl | assumption

theorem info_nat (t) : (info t).nat =
    if __eo_to_smt_nat_is_valid t then some (__eo_to_smt_nat t) else none := by
  unfold info
  unfold extra
  split <;> try rfl
  rw [__eo_to_smt_nat_is_valid] <;> first | rfl | assumption

theorem one_sort (o x) : oneSort o (info x) = __eo_to_smt_type (.Apply (.UOp o) x) := by
  cases o <;> try rfl
  unfold oneSort
  rw [info_nat]
  cases x <;> try rfl
  rename_i n
  simp only [__eo_to_smt_nat_is_valid, __eo_to_smt_nat, __eo_to_smt_type, native_ite]
  by_cases h : native_zleq 0 n = true <;> simp [h]

theorem two_sort (o x y) : twoSort o (info x).sort (info y).sort =
    __eo_to_smt_type (.Apply (.Apply (.UOp o) x) y) := by
  cases o <;> rfl

theorem one_extra (o x) :
    (if o == UserOp._at__at_TypedList_nil then
        Extra.elements (native_ite (__smtx_type_wf (info x).sort) (info x).sort .None)
      else .other) = extra (.Apply (.UOp o) x) := by
  cases o <;> rfl

theorem two_extra (o x y) :
    (if o == UserOp._at__at_TypedList_cons then
        Extra.elements (native_ite (native_Teq (ty x) (info y).elements) (ty x) .None)
      else .other) = extra (.Apply (.Apply (.UOp o) x) y) := by
  rw [info_elements]
  cases o <;> rfl

theorem app_one (o x) : app (spec (.UOp o)) (info x) = spec (.Apply (.UOp o) x) := by
  simp only [spec, head, app, info_type, one_sort, one_extra, info_elements]
  exact congrArg (fun v => Entry.mk ⟨v, _, _⟩ _) ((unary o).property x)

theorem app_two (o x y) : app (spec (.Apply (.UOp o) x)) (info y) =
    spec (.Apply (.Apply (.UOp o) x) y) := by
  simp only [spec, head, app, info_type, two_sort, two_extra, info_vars]
  exact congrArg (fun v => Entry.mk ⟨v, _, _⟩ _) ((binary o).property x y)

theorem app_three (o x y z) : app (spec (.Apply (.Apply (.UOp o) x) y)) (info z) =
    spec (.Apply (.Apply (.Apply (.UOp o) x) y) z) := by
  simp only [spec, head, app, info_type]
  exact congrArg (fun v => Entry.mk ⟨v, .None, .other⟩ _) ((ternary o).property x y z)

theorem app_four (o w x y z) : app (spec (.Apply (.Apply (.Apply (.UOp o) w) x) y)) (info z) =
    spec (.Apply (.Apply (.Apply (.Apply (.UOp o) w) x) y) z) := by
  simp only [spec, head, app, info_type]
  exact congrArg (fun v => Entry.mk ⟨v, .None, .other⟩ .other) ((quaternary o).property w x y z)

end Kairos.Translate.Direct
