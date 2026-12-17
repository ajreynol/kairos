import Kairos.Translate.Store
import Kairos.Translate.Check
import KairosVerification.Runtime.Match
import KairosVerification.Checker.Types

/-!
An entry records only the fact needed by a parent application or by a
translation check. No property is required of an unknown entry.
-/

namespace Kairos.Translate.Direct
open Eo Smtm SmtEval Store

/-- These applications always translate via SMT function application.
A builtin such as a datatype selector has its own translation and typing. -/
inductive Symbol : Term → Prop
  | const (i T) : Symbol (.UConst i T)
  | var (s T) : Symbol (.Var (.String s) T)
  | app {f} (hf : Symbol f) (x) : Symbol (.Apply f x)

theorem Symbol.translate {f} (h : Symbol f) (x : Term) :
    __eo_to_smt (.Apply f x) = .Apply (__eo_to_smt f) (__eo_to_smt x) := by
  rw [← toSmtOpen.eq]
  -- The translator looks at up to four applications to identify a builtin.
  cases h <;> first | rfl | (rename_i _ hf _; cases hf)
  all_goals first | rfl | (rename_i _ hf _; cases hf)
  all_goals first | rfl | (rename_i _ hf _; cases hf)
  all_goals rfl

theorem Symbol.type {f} (h : Symbol f) (x : Term) :
    ty (.Apply f x) = __smtx_typeof_apply (ty f) (ty x) := by
  unfold ty
  rw [h.translate, ← typeofOpen.eq]
  cases h with
  | const i T => rw [← toSmtOpen.eq (.UConst i T)]; rfl
  | var s T => rw [← toSmtOpen.eq (.Var (.String s) T)]; rfl
  | app hf x => rw [hf.translate x]; rfl

def Ok (x : Term) : Entry → Prop
  | .unknown => True
  | .value t => t = ty x
  | .symbol t => t = ty x ∧ Symbol x
  | .sort t => t = __eo_to_smt_type x
  | .list b => b = listB {} x
  | .elements t => t = __eo_to_smt_typed_list_elem_type x

theorem one_ok (op : UserOp) {x : Term} {a : Entry} (h : Ok x a) :
    Ok (.Apply (.UOp op) x) (one op a) := by
  unfold one
  split <;> (try split) <;> simp only [Ok] at *
  · rw [h, __eo_to_smt_type]
  · rw [h, __eo_to_smt_type]
  · rw [h, __eo_to_smt_typed_list_elem_type]
  · rw [h]; exact typeof_toSmt_distinct x
  · rename_i f _
    rw [h]
    exact f.property x

theorem two_ok (op : UserOp) {x y : Term} {a b : Entry} (h : Ok x a) (g : Ok y b) :
    Ok (.Apply (.Apply (.UOp op) x) y) (two op a b) := by
  unfold two
  split <;> (try split) <;> simp only [Ok] at *
  · rw [h, g, __eo_to_smt_type]
  · rw [h, g, __eo_to_smt_typed_list_elem_type]
    rfl
  · rename_i f _
    rw [h, g]
    exact f.property x y

theorem three_ok (op : UserOp) {x y z : Term} {a b c : Entry}
    (h : Ok x a) (g : Ok y b) (k : Ok z c) :
    Ok (.Apply (.Apply (.Apply (.UOp op) x) y) z) (three op a b c) := by
  unfold three
  split <;> (try split) <;> simp only [Ok] at *
  · rename_i f _ _ _ _
    rw [h, g, k]
    exact f.property x y z

variable {sem : Sem} {σ : Store} {ts : Table}

def Valid (σ : Store) (ts : Table) := ∀ i, Ok (σ.decode i) (raw ts i)

theorem Valid.get_ok (h : Valid σ ts) (i : Id) : Ok (σ.decode i) (get ts i) := by
  specialize h i
  unfold get
  split
  · rename_i e
    rw [e] at h
    exact h.1
  · exact h

theorem val_eq (h : Valid σ ts) {i : Id} {t : SmtType} (e : get ts i = .value t) :
    t = ty (σ.decode i) := by simpa only [e, Ok] using h.get_ok i

theorem sort_eq (h : Valid σ ts) {i : Id} {t : SmtType} (e : get ts i = .sort t) :
    t = __eo_to_smt_type (σ.decode i) := by simpa only [e, Ok] using h.get_ok i

theorem list_eq (h : Valid σ ts) {i : Id} {b : Bool} (e : get ts i = .list b) :
    b = listB {} (σ.decode i) := by simpa only [e, Ok] using h.get_ok i

theorem numeral_eq (n : Int) : __eo_to_smt (.Numeral n) = .Numeral n :=
  (toSmtOpen.eq _).symm

theorem builtin_ok (hI : Inv sem σ) (h : Valid σ ts) (f x : Id) :
    Ok (.Apply (σ.decode f) (σ.decode x)) (builtin σ ts f x) := by
  unfold builtin
  split <;> try trivial
  · rename_i e
    split <;> try trivial
    rename_i n hx
    rw [decode_of_view hI e, decode_of_view hI hx]
    simp only [Node.toTerm, Ok, __eo_to_smt_type]
  · rename_i e
    rw [decode_of_view hI e]
    exact one_ok _ (h.get_ok x)
  · rename_i e
    split <;> try trivial
    rename_i k n t _ hi ht
    rw [decode_of_view hI e]
    simp only [Node.toTerm, Ok, decode_of_view hI hi, val_eq h ht, ← numeral_eq]
    exact k.property _ _
  · rename_i e
    split <;> try trivial
    rename_i k n m t _ hi hj ht
    rw [decode_of_view hI e]
    simp only [Node.toTerm, Ok, decode_of_view hI hi, decode_of_view hI hj, val_eq h ht, ← numeral_eq]
    exact k.property _ _ _
  · rename_i g y e
    rw [decode_of_view hI e, Node.toTerm]
    split <;> try trivial
    · rename_i eg
      rw [decode_of_view hI eg]
      exact two_ok _ (h.get_ok y) (h.get_ok x)
    · rename_i q z eg
      split <;> try trivial
      rename_i eq
      rw [decode_of_view hI eg, Node.toTerm, decode_of_view hI eq]
      exact three_ok _ (h.get_ok z) (h.get_ok y) (h.get_ok x)
    · rename_i eg
      split <;> try trivial
      rename_i ht hu
      rw [decode_of_view hI eg]
      simp only [Node.toTerm, Ok, sort_eq h ht, sort_eq h hu, __eo_to_smt_type]
    · rename_i eg
      split <;> try trivial
      rename_i ht hb
      rw [decode_of_view hI eg]
      simp only [Node.toTerm, Ok, val_eq h ht, list_eq h hb, listB, hasB, ty, (tyOf _ _).2]

theorem app_ok (hI : Inv sem σ) (h : Valid σ ts) (f x : Id) :
    Ok (.Apply (σ.decode f) (σ.decode x)) (app σ ts f x) := by
  unfold app
  split
  · rename_i e
    have hf := h f
    rw [e] at hf
    split
    · rename_i hx
      exact ⟨by rw [hf.1, val_eq h hx, hf.2.type], hf.2.app _⟩
    · trivial
  · exact builtin_ok hI h f x

theorem node_ok (hI : Inv sem σ) (h : Valid σ ts) (n : Node) :
    Ok (n.toTerm σ.decode) (node σ ts n) := by
  unfold node
  split
  · exact app_ok hI h _ _
  · simp only [Ok, Node.toTerm]; rw [← folded]; rfl
  · simp only [Ok, Node.toTerm]; rw [← folded]; rfl
  · simp only [Ok, Node.toTerm]; rw [← folded]; rfl
  · simp only [Ok, Node.toTerm]; rw [← folded]; rfl
  · simp only [Ok, Node.toTerm]; rw [← folded]; rfl
  · simp only [Ok, Node.toTerm, __eo_to_smt_type]
  · simp only [Ok, Node.toTerm, __eo_to_smt_type]
  · simp only [Ok, Node.toTerm, __eo_to_smt_type]
  · simp only [Ok, Node.toTerm, __eo_to_smt_type]
  · simp only [Ok, Node.toTerm, __eo_to_smt_type]
  · simp only [Ok, Node.toTerm, __eo_to_smt_type]
  · rfl
  · split <;> try trivial
    rename_i ht
    simp only [Ok, sort_eq h ht, Node.toTerm]
    exact ⟨by rw [← folded]; rfl, .const ..⟩
  · split <;> try trivial
    rename_i hs ht
    simp only [Ok, sort_eq h ht, Node.toTerm, decode_of_view hI hs]
    exact ⟨by rw [← folded]; rfl, .var ..⟩
  · trivial

theorem table_valid (hI : Inv sem σ) : Valid σ (table σ) := by
  let P := fun (n : Nat) (ts : Table) => ts.size = n ∧ Valid σ ts
  suffices P σ.size (table σ) from this.2
  apply Array.foldl_induction P
  · simp [P, Valid, raw, Ok]
  · rintro ⟨k, hk⟩ a ⟨hs, ih⟩
    refine ⟨by simp [hs], fun i => ?_⟩
    simp only [raw, Array.getElem?_push, hs]
    by_cases hi : i = k
    · subst i
      simp only [ite_true, Option.getD_some]
      rw [decode_view' hI, view, Array.getElem?_eq_getElem hk]
      exact node_ok hI ih _
    · rw [ite_eq_right hi]
      exact ih i

/-- A successful answer agrees with the corresponding Logos check, including
when that answer is false. -/
def Agrees (r : Option Bool) (b : Bool) : Prop := ∀ v, r = some v → v = b

theorem both_ok {a b : Bool} {p : Option Bool} {q : Option Bool}
    (hp : Agrees p a) (hq : Agrees q b) : Agrees (both p (fun _ => q)) (a && b) := by
  cases p with
  | none => simp [Agrees, both]
  | some v =>
    rw [← hp v rfl]
    cases v <;> simp [Agrees, both] at *
    exact hq

theorem has_ok (h : Valid σ ts) (i : Id) :
    Agrees (has ts i) (hasB {} (σ.decode i)) := by
  unfold has
  split
  · rename_i ht
    simp [Agrees, hasB, val_eq h ht, ty, (tyOf _ _).2]
  · simp [Agrees]

theorem isBool_ok (h : Valid σ ts) (i : Id) :
    Agrees (isBool ts i) (ty (σ.decode i) == SmtType.Bool) := by
  unfold isBool
  split
  · rename_i ht
    simp [Agrees, val_eq h ht]
  · simp [Agrees]

theorem list_ok (h : Valid σ ts) (i : Id) :
    Agrees (list ts i) (listB {} (σ.decode i)) := by
  unfold list
  split
  · rename_i ht
    simp [Agrees, list_eq h ht]
  · simp [Agrees]

theorem args_ok (h : Valid σ ts) (as : KArgList) :
    Agrees (args ts as) (argsB {} (as.dec σ)) := by
  induction as with
  | nil => simp [args, argsB, KArgList.dec, Agrees]
  | cons i rest ih => exact both_ok (has_ok h i) ih

theorem step_ok (h : Valid σ ts) (r : CRule) (as : KArgList) :
    Agrees (step ts r as) (__eo_translatable_rule_args r (as.dec σ)) := by
  unfold step
  split
  · rename_i hr
    rw [(ordinary r).property hr, ← argsB_eq {}]
    exact args_ok h as
  · have hl := list_ok h
    have ht := has_ok h
    rw [listB_eq] at hl
    rw [hasB_eq] at ht
    split
    · rename_i i j _
      exact both_ok (hl i) (hl j)
    · rename_i i j k _
      exact both_ok (ht i) (both_ok (hl j) (hl k))
    · rename_i i j k _
      exact both_ok (ht i) (both_ok (hl j) (hl k))
    · rename_i i _
      exact hl i
    · simp [Agrees]

theorem cmd_ok (h : Valid σ ts) (c : KCmd) :
    Agrees (cmd ts c) (cmdB {} (c.dec σ)) := by
  cases c with
  | assume_push i => exact has_ok h i
  | step r a p =>
    simp only [cmd, KCmd.dec, cmdB, hasB_eq, listB_eq, wfTermB_eq, wfElemB_eq, argsB_eq,
      ruleArgsOpen.eq]
    exact step_ok h r a
  | step_pop | check_proven => simp [Agrees, cmd, KCmd.dec, cmdB]

theorem cmds_ok (h : Valid σ ts) (cs : KCmdList) :
    Agrees (cmds ts cs) (cmdsB {} (cs.dec σ)) := by
  induction cs with
  | nil => simp [cmds, cmdsB, KCmdList.dec, Agrees]
  | cons c cs ih => exact both_ok (cmd_ok h c) ih

theorem all_ok {p : Id → Option Bool} {q : Term → Bool}
    (h : ∀ i, Agrees (p i) (q (σ.decode i))) (is : List Id) :
    Agrees (all p is) ((is.map σ.decode).all q) := by
  induction is with
  | nil => simp [all, Agrees]
  | cons i is ih =>
    simp only [List.map_cons, List.all_cons]
    exact both_ok (h i) ih

theorem check_ok (hI : Inv sem σ) (refs assums : List Id) (cs : KCmdList) :
    Agrees (check σ refs assums cs)
      (kairos_check_reference_translation (refs.map σ.decode) (assums.map σ.decode)
        (cs.dec σ)) := by
  have h := table_valid hI
  rw [kairos_check_reference_translation_eq, Bool.and_assoc]
  have ht : hasB {} = fun t => decide (eoHasSmtTranslation t) :=
    funext fun t => Bool.eq_iff_iff.mpr ((hasB_iff {} t).trans decide_eq_true_iff.symm)
  unfold logos_check_translatableAssumptionList logos_check_cmdListTranslationOk
  rw [← ht, ← cmdsB_eq {}]
  exact both_ok (all_ok (q := fun t => ty t == SmtType.Bool) (isBool_ok h) refs)
    (both_ok (all_ok (q := hasB {}) (has_ok h) assums) (cmds_ok h cs))

end Kairos.Translate.Direct
