/-
The checker, above the rule dispatch: commands, command lists, assumption
lists, and the end-to-end theorem.
-/
import Kairos.Checker.Main
import KairosVerification.Gen.Dispatch
import KairosVerification.Runtime.Compact

set_option linter.unusedVariables false

namespace Kairos.Checker
open Eo Kairos Store SmtEval Kairos.Gen

variable {σ : Store} {Γ : List Fact}
theorem findPush_some {a : Array KStateObj} :
    ∀ {i j : Nat} {A : Id}, findPush a i = some (j, A) → a[j]? = some (.assume_push A)
  | 0, _, _, h => by simp [findPush] at h
  | i + 1, j, A, h => by
    simp only [findPush] at h
    split at h
    · rename_i A' h'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact h'
    · exact findPush_some h

/-- Logos's walk down to the most recent `assume_push`, from the top `i`
objects of a state, as `findPush`. -/
theorem step_pop_decL (S : CState) (r : CRule) (args : CArgList) (prems : CIndexList)
    (a : Array KStateObj) (b : Bool) : ∀ i, i ≤ a.size →
    __eo_invoke_cmd_step_pop S (KState.decL σ b (a.toList.take i).reverse) r args prems =
      match findPush a i with
      | some (j, A) => __eo_push_proven (__eo_cmd_step_pop_proven S r args (σ.decode A) prems)
          (KState.decL σ b (a.toList.take j).reverse)
      | none => .Stuck
  | 0, _ => by
    simp only [List.take_zero, List.reverse_nil, findPush, KState.decL]
    rw [__eo_invoke_cmd_step_pop.eq_3] <;> cases b <;> simp
  | i + 1, hi => by
    have hget : a.toList[i]? = some a[i] := by simp
    rw [List.take_add_one, hget]
    simp only [Option.toList_some, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, KState.decL, findPush,
      show a[i]? = some a[i] from by simp]
    cases h : a[i] with
    | assume_push A => simp only [KStateObj.dec]; rw [__eo_invoke_cmd_step_pop.eq_1]
    | assume F =>
      simp only [KStateObj.dec]
      rw [__eo_invoke_cmd_step_pop.eq_2]; kside
      exact step_pop_decL S r args prems a b i (by omega)
    | proven F =>
      simp only [KStateObj.dec]
      rw [__eo_invoke_cmd_step_pop.eq_2]; kside
      exact step_pop_decL S r args prems a b i (by omega)

theorem k_invoke_cmd_step_pop_sim (fuel : Nat) (hI : Inv sem σ) {s : KState} (hs : s.valid σ)
    (r : CRule) {args : KArgList} (hargs : args.valid σ) (prems : CIndexList) :
    SimR stateRep sem σ (k_invoke_cmd_step_pop fuel s r args prems)
      (__eo_invoke_cmd_step_pop (s.dec σ) (s.dec σ) r (args.dec σ) prems) := by
  have e : KState.decL σ s.stuck (s.objs.toList.take s.objs.size).reverse = s.dec σ := by
    simp only [KState.dec]; rw [List.take_of_length_le (by simp)]
  have := step_pop_decL (σ := σ) (s.dec σ) r (args.dec σ) prems s.objs s.stuck s.objs.size (Nat.le_refl _)
  rw [e] at this
  rw [this]
  unfold k_invoke_cmd_step_pop
  match hf : findPush s.objs s.objs.size with
  | some (j, A) =>
    have hA : A < σ.size :=
      hs (.assume_push A) (Array.mem_toList_iff.mpr (Array.mem_of_getElem? (findPush_some hf)))
    have hs2 : ({ s with objs := s.objs.shrink j } : KState).valid σ :=
      fun x hx => hs x (List.mem_of_mem_take (by simpa [Array.toList_shrink] using hx))
    have hd2 : ({ s with objs := s.objs.shrink j } : KState).dec σ =
        KState.decL σ s.stuck (s.objs.toList.take j).reverse := by
      simp [KState.dec]
    have hΓ := Ctx.cons (f := Fact.state ({ s with objs := s.objs.shrink j } : KState)
      (({ s with objs := s.objs.shrink j } : KState).dec σ)) ⟨hs2, rfl⟩ (Ctx.nil σ)
    refine SimR.step hΓ (simR_of (k__eo_cmd_step_pop_proven_sim fuel hI hs r hargs hA prems))
      fun t σ1 hI1 hΓ1 => ?_
    have ht := hΓ1.term (.head _)
    have hs21 := Ctx.state hΓ1 (.tail _ (.head _))
    exact (k_push_proven_sim fuel hI1 ht.1 hs21.1).congr (by rw [ht.2, hs21.2, hd2])
  | none => exact SimR.pure hI (KState.valid_Stuck σ) rfl

theorem k_assume_guard_sim (fuel : Nat) (hI : Inv sem σ) {F : Id} (hF : F < σ.size) :
    Sim sem σ (k_assume_guard fuel F)
      (__eo_and (__eo_is_bool_type (σ.decode F)) (__eo_is_closed (σ.decode F))) := by
  have hΓ := Ctx.arg hF (Ctx.nil σ)
  refine Sim.step hΓ ((allS__eo_is_bool_type fuel) hI hF) fun b σ1 hI1 hΓ1 => ?_
  refine Sim.step hΓ1 (C__eo_is_closed (allS__eo_is_closed fuel) hI1 hΓ1 (.tail _ (.head _)))
    fun c σ2 hI2 hΓ2 => ?_
  exact C__eo_and (allS__eo_and fuel) hI2 hΓ2 (.tail _ (.head _)) (.head _)

theorem k_invoke_cmd_sim (fuel : Nat) (hI : Inv sem σ) (S : KState) (c : KCmd) (hS : S.valid σ)
    (hc : c.valid σ) :
    SimR stateRep sem σ (k_invoke_cmd fuel S c) (__eo_invoke_cmd (S.dec σ) (c.dec σ)) := by
  unfold k_invoke_cmd
  by_cases hst : (S.stuck && S.objs.isEmpty) = true
  · simp only [hst, ↓reduceIte]
    rw [KState.dec_eq_Stuck.mpr hst, __eo_invoke_cmd.eq_1]
    exact SimR.pure hI (KState.valid_Stuck σ) rfl
  · have hne : S.dec σ = .Stuck → False := fun h => hst (KState.dec_eq_Stuck.mp h)
    simp only [hst, Bool.false_eq_true, ↓reduceIte]
    cases c with
    | assume_push F =>
      have hΓ := Ctx.arg (show F < σ.size from hc)
        (Ctx.cons (f := Fact.state S (S.dec σ)) ⟨hS, rfl⟩ (Ctx.nil σ))
      simp only [KCmd.dec]
      rw [__eo_invoke_cmd.eq_2 _ _ hne]
      refine SimR.step hΓ (simR_of (k_assume_guard_sim fuel hI hc)) fun a σ1 hI1 hΓ1 => ?_
      have ha := hΓ1.term (.head _)
      have hF1 := hΓ1.term (.tail _ (.head _))
      have hS1 := Ctx.state hΓ1 (.tail _ (.tail _ (.head _)))
      have := k_push_check_sim (mk := .assume_push) (lmk := .assume_push) (fun _ _ => rfl)
        (fun _ => rfl) __eo_push_assume_check.eq_1
        (fun b F S h => by rw [__eo_push_assume_check.eq_2]; exact h) hI1 hF1.1 hS1.1 (b := a)
      rw [ha.2, hF1.2, hS1.2] at this
      exact this
    | check_proven F =>
      simp only [KCmd.dec]
      rw [__eo_invoke_cmd.eq_3 _ _ hne]
      exact k_invoke_cmd_check_proven_sim fuel hI _ hS hc
    | step r args prems =>
      have hΓ := Ctx.cons (f := Fact.state S (S.dec σ)) ⟨hS, rfl⟩ (Ctx.nil σ)
      simp only [KCmd.dec]
      rw [__eo_invoke_cmd.eq_4 _ _ _ _ hne]
      refine SimR.step hΓ (simR_of (k__eo_cmd_step_proven_sim fuel hI hS r hc prems))
        fun t σ1 hI1 hΓ1 => ?_
      have ht := hΓ1.term (.head _)
      have hS1 := Ctx.state hΓ1 (.tail _ (.head _))
      exact (k_push_proven_sim fuel hI1 ht.1 hS1.1).congr (by rw [ht.2, hS1.2])
    | step_pop r args prems =>
      simp only [KCmd.dec]
      rw [__eo_invoke_cmd.eq_5 _ _ _ _ hne]
      exact k_invoke_cmd_step_pop_sim fuel hI hS r hc prems

/-! ## Compaction keeps the state -/

theorem KStateObj.rename?_spec {f : Id → Option Id} {so so' : KStateObj}
    (h : so.rename? f = some so') :
    f so.id = some so'.id ∧ ∀ σ τ : Store, τ.decode so'.id = σ.decode so.id → so'.dec τ = so.dec σ := by
  cases so <;> simp only [KStateObj.rename?, Option.map_eq_some_iff] at h <;>
    obtain ⟨j, hj, rfl⟩ := h <;> exact ⟨hj, fun σ τ hd => by simp [KStateObj.dec, KStateObj.id] at hd ⊢; exact hd⟩

theorem renameObjs_spec {σ τ : Store} {f : Id → Option Id}
    (hf : ∀ c c', f c = some c' → c' < τ.size ∧ τ.decode c' = σ.decode c) :
    ∀ (l acc l' : List KStateObj), renameObjs f l acc = some l' → (∀ so ∈ acc, so.valid τ) →
      (∀ so ∈ l', so.valid τ) ∧
        l'.map (KStateObj.dec τ) = acc.reverse.map (KStateObj.dec τ) ++ l.map (KStateObj.dec σ)
  | [], acc, l', h, hacc => by
    simp only [renameObjs, Option.some.injEq] at h; subst h
    exact ⟨fun so hso => hacc so (List.mem_reverse.mp hso), by simp⟩
  | so :: l, acc, l', h, hacc => by
    unfold renameObjs at h
    split at h
    · rename_i so' hso
      have hs := KStateObj.rename?_spec hso
      have hv := hf _ _ hs.1
      have ih := renameObjs_spec hf l (so' :: acc) l' h (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hv.1
        · exact hacc x hx)
      refine ⟨ih.1, ?_⟩
      rw [ih.2]; simp [hs.2 σ τ hv.2]
    · cases h

theorem KState.decL_congr {σ τ : Store} (b : Bool) :
    ∀ (l l' : List KStateObj), l'.map (KStateObj.dec τ) = l.map (KStateObj.dec σ) →
      KState.decL τ b l' = KState.decL σ b l
  | [], [], _ => rfl
  | so :: l, so' :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [KState.decL, h.1, KState.decL_congr b l l' h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **Compacting keeps the state:** it reads in the new store as it did. -/
theorem k_compact_spec {σ : Store} {n0 : Nat} (hI : Inv sem σ) (h3 : 3 ≤ n0) (hn : n0 ≤ σ.size)
    {S : KState} :
    Ok (k_compact n0 S) σ (fun S' τ =>
      Inv sem τ ∧ n0 ≤ τ.size ∧ (∀ i, i < n0 → τ.nodes[i]? = σ.nodes[i]?) ∧
        S'.valid τ ∧ S'.dec τ = S.dec σ) := by
  unfold k_compact
  apply Ok.bind
  apply Ok.mono (compact_spec _ hI h3 hn)
  intro map τ ⟨hIτ, hP, hpre, hren⟩
  split
  · rename_i l hl
    have h := renameObjs_spec hren S.objs.toList [] l hl (fun _ h => by simp at h)
    refine ⟨hIτ, hP.1, hpre, fun so hso => h.1 so (by simpa using hso), ?_⟩
    simp only [KState.dec]
    apply KState.decL_congr
    simp [List.map_reverse, h.2]
  · exact Ok.throw

theorem Ok.withStore_bind {α β : Type} {f : Store → K α} {k : α → K β} {σ : Store}
    {Q : β → Store → Prop} (h : Ok (f σ >>= k) σ Q) : Ok (withStore f >>= k) σ Q := h

/-- The commands, with compaction, from a store whose first ids are those of
`P`, which holds the commands' arguments. -/
theorem k_invoke_cmd_list_sim (fuel : Nat) (P : Store) (h3 : 3 ≤ P.size) :
    ∀ (cs : KCmdList) (lim : Nat) {σ : Store} {S : KState}, Inv sem σ → Extends P σ →
      S.valid σ → cs.valid P →
      Ok (k_invoke_cmd_list fuel P.size lim S cs) σ (fun S' σ' =>
        Inv sem σ' ∧ Extends P σ' ∧ S'.valid σ' ∧
          S'.dec σ' = __eo_invoke_cmd_list (S.dec σ) (cs.dec P))
  | .nil, lim, σ, S, hI, hP, hS, _ => by
    simp only [k_invoke_cmd_list, KCmdList.dec]
    rw [__eo_invoke_cmd_list.eq_1]
    exact ⟨hI, hP, hS, rfl⟩
  | .cons c cs, lim, σ, S, hI, hP, hS, ⟨hc, hcs⟩ => by
    have hcσ := KCmd.mono hP c hc
    simp only [k_invoke_cmd_list, KCmdList.dec]
    rw [__eo_invoke_cmd_list.eq_2, ← hcσ.2]
    apply Ok.bind
    apply Ok.mono (k_invoke_cmd_sim fuel hI S c hS hcσ.1)
    intro S' σ1 p1
    have hP1 := hP.trans p1.ext
    apply Ok.withStore_bind
    show Ok (if σ1.nodes.size > lim then _ else _) σ1 _
    split
    · apply Ok.bind
      apply Ok.mono (k_compact_spec p1.inv h3 hP1.size_le)
      intro S'' τ ⟨hIτ, hnτ, hpre, hvτ, hdτ⟩
      apply Ok.withStore_bind
      have hPτ : Extends P τ := ⟨hnτ, fun i hi => by rw [hpre i hi]; exact hP1.same i hi⟩
      refine Ok.mono (k_invoke_cmd_list_sim fuel P h3 cs _ hIτ hPτ hvτ hcs) ?_
      intro S3 σ3 ⟨hI3, hE3, hv3, hd3⟩
      exact ⟨hI3, hE3, hv3, by rw [hd3, hdτ]; exact congrArg (__eo_invoke_cmd_list · _) p1.dec⟩
    · refine Ok.mono (k_invoke_cmd_list_sim fuel P h3 cs _ p1.inv hP1 p1.valid hcs) ?_
      intro S3 σ3 ⟨hI3, hE3, hv3, hd3⟩
      exact ⟨hI3, hE3, hv3, by rw [hd3]; exact congrArg (__eo_invoke_cmd_list · _) p1.dec⟩

theorem k_state_is_refutation_sim (fuel : Nat) (hI : Inv sem σ) {s : KState} (hs : s.valid σ) :
    SimR (natRep Bool) sem σ (k_state_is_refutation fuel s) (__eo_state_is_refutation (s.dec σ)) := by
  have hΓ := Ctx.cons (f := Fact.state s (s.dec σ)) ⟨hs, rfl⟩ (Ctx.nil σ)
  rw [__eo_state_is_refutation]
  refine SimR.step hΓ (simR_of (intern_leaf hI rfl)) fun f σ1 hI1 hΓ1 => ?_
  have hf := hΓ1.term (.head _)
  have hs1 := Ctx.state hΓ1 (.tail _ (.head _))
  refine SimR.step hΓ1 ((k_invoke_cmd_check_proven_sim fuel hI1 s hs1.1 hf.1).congr
    (by rw [hs1.2, hf.2] <;> rfl)) fun s' σ2 hI2 hΓ2 => ?_
  have hs' := Ctx.state hΓ2 (.head _)
  exact (SimR.native hI2).congr (by rw [k_state_is_closed_eq (σ := σ2), hs'.2] <;> rfl)

theorem k_invoke_assume_list_sim (fuel : Nat) {S : KState} :
    ∀ (as : KArgList) {σ : Store}, Inv sem σ → S.valid σ → as.valid σ →
      SimR stateRep sem σ (k_invoke_assume_list fuel S as)
        (__eo_invoke_assume_list (S.dec σ) (as.dec σ))
  | .nil, σ, hI, hS, _ => by
    simp only [k_invoke_assume_list, KArgList.dec]
    rw [__eo_invoke_assume_list.eq_1]
    exact SimR.pure hI hS rfl
  | .cons F as, σ, hI, hS, ⟨hF, has⟩ => by
    have hΓ := Ctx.arg hF (Ctx.cons (f := Fact.state S (S.dec σ)) ⟨hS, rfl⟩ (Ctx.nil σ))
    simp only [k_invoke_assume_list, KArgList.dec]
    rw [__eo_invoke_assume_list.eq_2]
    refine SimR.step hΓ (k_invoke_assume_list_sim fuel as hI hS has) fun rest σ1 hI1 hΓ1 => ?_
    have hF1 := hΓ1.term (.tail _ (.head _))
    refine SimR.step hΓ1 (simR_of (k_assume_guard_sim fuel hI1 hF1.1)) fun a σ2 hI2 hΓ2 => ?_
    have ha := hΓ2.term (.head _)
    have hrest := Ctx.state hΓ2 (.tail _ (.head _))
    have hF2 := hΓ2.term (.tail _ (.tail _ (.head _)))
    have := k_push_check_sim (mk := .assume) (lmk := .assume) (fun _ _ => rfl) (fun _ => rfl)
      __eo_push_input_assume_check.eq_1
      (fun b F S h => by rw [__eo_push_input_assume_check.eq_2]; exact h) hI2 hF2.1 hrest.1 (b := a)
    rw [ha.2, hF2.2, hrest.2, hF1.2] at this
    exact this

theorem k_checker_is_refutation_sim (fuel : Nat) (hI : Inv sem σ) {as : KArgList} {cs : KCmdList}
    (has : as.valid σ) (hcs : cs.valid σ) :
    SimR (natRep Bool) sem σ (k_checker_is_refutation fuel as cs)
      (__eo_checker_is_refutation (as.dec σ) (cs.dec σ)) := by
  have h3 : 3 ≤ σ.size := (Array.getElem?_eq_some_iff.mp hI.false2).1
  unfold k_checker_is_refutation SimR
  apply Ok.withStore_bind
  apply Ok.bind
  apply Ok.pure
  apply Ok.bind
  apply Ok.mono (k_invoke_assume_list_sim fuel as hI (KState.valid_nil σ) has)
  intro s σ1 p1
  apply Ok.bind
  apply Ok.mono (k_invoke_cmd_list_sim fuel σ h3 cs _ p1.inv p1.ext p1.valid hcs)
  intro s' σ2 ⟨hI2, hE2, hv2, hd2⟩
  apply Ok.mono (k_state_is_refutation_sim fuel hI2 hv2)
  intro b σ3 p3
  refine ⟨p3.inv, hE2.trans p3.ext, trivial, ?_⟩
  have h1 : KState.dec σ1 s = __eo_invoke_assume_list CState.nil (as.dec σ) := p1.dec
  rw [p3.dec, hd2, h1, __eo_checker_is_refutation]

/-! ## The theorem -/
/-- On a store: if Kairos's checker accepts ids standing for assumptions and
commands, Logos's checker accepts what they stand for. The central theorem,
`kairos_refines_logos` (Checker/Api), is stated on Logos's values instead. -/
theorem kairos_refines_logos_store (fuel : Nat) (σ : Store) (hI : Inv sem σ) {as : KArgList}
    {cs : KCmdList} (has : as.valid σ) (hcs : cs.valid σ) :
    Ok (k_checker_is_refutation fuel as cs) σ (fun b _ =>
      b = true → __eo_checker_is_refutation (as.dec σ) (cs.dec σ) = true) :=
  Ok.mono (k_checker_is_refutation_sim fuel hI has hcs) fun b _ p h => p.dec ▸ h

end Kairos.Checker
