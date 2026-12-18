import KairosVerification.Translate.Entry
import KairosVerification.Translate.Indexed

namespace Kairos.Translate.Direct
open Eo Smtm SmtEval

theorem app_generic (f x : Term) (hh : head f = .other)
    (ht : __eo_to_smt (.Apply f x) = .Apply (__eo_to_smt f) (__eo_to_smt x))
    (hs : __eo_to_smt_type (.Apply f x) = .None)
    (he : extra (.Apply f x) = .other)
    (ha : head (.Apply f x) = .other) :
    app (spec f) (info x) = spec (.Apply f x) := by
  simp only [spec, hh, app, ha, info_type]
  exact congrArg (fun v => Entry.mk ⟨v, .None, .other⟩ .other) (generic f x ht) |>.trans
    (by simp only [info, hs, he])

theorem app_list (x y : Term) :
    app (spec (.Apply .__eo_List_cons x)) (info y) =
      spec (.Apply (.Apply .__eo_List_cons x) y) := by
  simp only [spec, head, app, info_type, info_list, info_var, info_vars]
  simp only [info, extra, listB, binders, hasB, (tyOf _ _).2, ty]
  rfl

theorem app_index (o i x) :
    app (spec (.UOp1 o i)) (info x) = spec (.Apply (.UOp1 o i) x) := by
  simp only [spec, head, app, info_type]
  exact congrArg (fun v => Entry.mk ⟨v, .None, .other⟩ _) (indexed_ok o i x)

theorem app_index₂ (o i j x) :
    app (spec (.UOp2 o i j)) (info x) = spec (.Apply (.UOp2 o i j) x) := by
  simp only [spec, head, app, info_type]
  exact congrArg (fun v => Entry.mk ⟨v, .None, .other⟩ .other) (indexed₂_ok o i j x)

theorem app_index_binary (o i x y) :
    app (spec (.Apply (.UOp1 o i) x)) (info y) = spec (.Apply (.Apply (.UOp1 o i) x) y) := by
  simp only [spec, head, app, info_type]
  exact congrArg (fun v => Entry.mk ⟨v, .None, .other⟩ .other) (indexedBinary_ok o i x y)

/-- At each depth the applications with an ordinary head use SMT apply.
The remaining cases are precisely the possible builtin spines. -/
theorem app_ok (f x : Term) : app (spec f) (info x) = spec (.Apply f x) := by
  cases f
  case UOp => exact app_one ..
  case UOp1 => exact app_index ..
  case UOp2 => exact app_index₂ ..
  case Apply g y =>
    cases g
    case UOp => exact app_two ..
    case UOp1 => exact app_index_binary ..
    case __eo_List_cons => exact app_list ..
    case Apply h z =>
      cases h
      case UOp => exact app_three ..
      case Apply k w =>
        cases k
        case UOp => exact app_four ..
        all_goals exact app_generic _ _ rfl (toSmtOpen.eq _).symm rfl rfl rfl
      all_goals exact app_generic _ _ rfl (toSmtOpen.eq _).symm rfl rfl rfl
    all_goals first | rfl | exact app_generic _ _ rfl (toSmtOpen.eq _).symm rfl rfl rfl
  all_goals first | rfl | exact app_generic _ _ rfl (toSmtOpen.eq _).symm rfl rfl rfl

theorem cons_eq (d : Id → Term) (c) :
    consSort (fun i => __eo_to_smt_type (d i)) c =
      __eo_to_smt_datatype_cons (KDecl.consToLogos d c) := by
  induction c <;> simp [consSort, KDecl.consToLogos, __eo_to_smt_datatype_cons, *]

theorem datatype_eq (d : Id → Term) (dt) :
    datatype (fun i => __eo_to_smt_type (d i)) dt =
      __eo_to_smt_datatype (KDecl.dtToLogos d dt) := by
  induction dt <;> simp [datatype, KDecl.dtToLogos, __eo_to_smt_datatype, cons_eq, *]

theorem declaration_eq (d : Id → Term) (dd) :
    declaration (fun i => __eo_to_smt_type (d i)) dd =
      __eo_to_smt_datatype_decl (KDecl.toDecl d dd) := by
  induction dd with
  | nil => rfl
  | cons e dd ih =>
    cases e
    simp [declaration, KDecl.toDecl, __eo_to_smt_datatype_decl, datatype_eq, ih]

theorem op₁_eq (o i) : Value.plain (op₁ o (__eo_to_smt_type i)) = val (.UOp1 o i) := by
  cases o <;> try rfl
  all_goals
    rw [← folded]
    simp only [toSmtOpen]
    cases __eo_to_smt_type i <;> rfl

theorem op₂_eq (o i j) : Value.plain (op₂ o (spec i) (spec j)) = val (.UOp2 o i j) := by
  cases o <;> try rfl
  case _at_const =>
    simp only [spec, op₂, info_nat]
    rw [← folded]
    simp only [toSmtOpen]
    cases __eo_to_smt_nat_is_valid i <;> rfl
  case _at_quantifiers_skolemize =>
    simp only [spec, op₂, info_nat]
    rw [← folded]
    cases i <;> try rfl
    rename_i f b
    cases f <;> try rfl
    rename_i g vs
    cases g <;> try rfl
    case Apply a _ => cases a <;> rfl
    rename_i op
    cases op <;> try rfl
    simp only [toSmtOpen, head]
    cases __eo_to_smt_nat_is_valid j
    · rfl
    · exact skolem_type vs (.not (__eo_to_smt b)) _

theorem op₃_eq (o i j k) : Value.plain (op₃ o (info i) (info j) (info k)) = val (.UOp3 o i j k) := by
  cases o <;> rw [← folded] <;> simp only [op₃, info_nat, info_type, toSmtOpen]
  · cases __eo_to_smt_nat_is_valid k
    · rfl
    · exact reComponent_eq _ _ _
  · cases __eo_to_smt_nat_is_valid k <;> cases hj : __eo_to_smt_nat_is_valid j <;> try rfl
    cases j <;> first | rfl | contradiction

theorem node_eq (d : Id → Term) (n) :
    node (fun i => spec (d i)) n = spec (n.toTerm d) := by
  cases n <;> try rfl
  case Apply => exact app_ok _ _
  case UOp o => cases o <;> rfl
  case UOp1 o i => exact congrArg (fun v => Entry.mk ⟨v, .None, .other⟩ _) (op₁_eq o (d i))
  case UOp2 o i j => exact congrArg (fun v => Entry.mk ⟨v, .None, .other⟩ _) (op₂_eq o (d i) (d j))
  case UOp3 o i j k => exact congrArg (fun v => Entry.mk ⟨v, .None, .other⟩ .other) (op₃_eq o (d i) (d j) (d k))
  case Var s i =>
    simp only [node, spec, info, Node.toTerm]
    generalize d s = t
    have string : extra t = .string → ∃ s, t = .String s := by
      unfold extra
      split <;> simp
    split
    · rename_i h
      obtain ⟨_, rfl⟩ := string h
      rfl
    · rename_i h
      cases t <;> first | rfl | exact absurd rfl h
  all_goals
    simp only [node, spec, info, Node.toTerm, declaration_eq]
    split <;> rename_i h <;> simp only [val, __eo_to_smt, __eo_to_smt_type,
      native_ite, h, ite_true] <;> rfl

end Kairos.Translate.Direct
