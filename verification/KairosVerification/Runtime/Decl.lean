/-
Datatype declarations in the store (`Kairos/Runtime/Decl.lean`) as facts: a
declaration, a datatype, a constructor or a list of constructors stands for
Logos's value when its ids are in the store and it reads as that value
(`declRep` and the others). The generated code's matchers, interning and calls
use the lemmas below.
-/
import KairosVerification.Runtime.Match
import KairosVerification.Runtime.Val
import KairosVerification.Runtime.DeclBase

namespace Kairos
open Eo Store SmtEval

variable {sem : Sem} {σ : Store} {Γ : List Fact}

/-- Its ids are in the store. -/
def KDecl.valid (σ : Store) (dd : KDecl) : Prop := ∀ j ∈ dd.ids, j < σ.size

/-- The Logos declaration it reads as. -/
def KDecl.dec (σ : Store) (dd : KDecl) : DatatypeDecl := dd.toDecl σ.decode

def KDt.valid (σ : Store) (t : KDt) : Prop := ∀ j ∈ t.ids, j < σ.size

def KDt.dec (σ : Store) (t : KDt) : Datatype := t.toDt σ.decode

theorem mono_ids {σ σ' : Store} (hE : Extends σ σ') {l : List Id} (h : ∀ j ∈ l, j < σ.size) :
    (∀ j ∈ l, j < σ'.size) ∧ ∀ j ∈ l, σ'.decode j = σ.decode j :=
  ⟨fun j hj => Nat.lt_of_lt_of_le (h j hj) hE.size_le, fun j hj => decode_extends hE j (h j hj)⟩

def consRep : RepD (List Id) DatatypeCons where
  dec σ c := KDecl.consToLogos σ.decode c
  valid σ c := ∀ j ∈ c, j < σ.size
  mono _ hE h := ⟨(mono_ids hE h).1, KDecl.consToLogos_congr (mono_ids hE h).2⟩

def dtListRep : RepD (List (List Id)) Datatype where
  dec σ cs := KDecl.dtToLogos σ.decode cs
  valid σ cs := ∀ j ∈ cs.flatten, j < σ.size
  mono _ hE h := ⟨(mono_ids hE h).1, KDecl.dtToLogos_congr (mono_ids hE h).2⟩

def declRep : RepD KDecl DatatypeDecl where
  dec := KDecl.dec
  valid := KDecl.valid
  mono _ hE h := ⟨(mono_ids hE h).1, KDecl.toDecl_congr (mono_ids hE h).2⟩

def dtRep : RepD KDt Datatype where
  dec := KDt.dec
  valid := KDt.valid
  mono _ hE h := ⟨(mono_ids hE h).1, KDt.toDt_congr (mono_ids hE h).2⟩

/-- The fact that the declaration `a` reads as `b`. -/
abbrev Fact.decl (a : KDecl) (b : DatatypeDecl) : Fact := ⟨declRep, a, b⟩

/-- The fact that the datatype `a` reads as `b`. -/
abbrev Fact.dt (a : KDt) (b : Datatype) : Fact := ⟨dtRep, a, b⟩

theorem Ctx.declValid (hΓ : Ctx σ Γ) {a : KDecl} {b : DatatypeDecl} (h : Fact.decl a b ∈ Γ) :
    ∀ j ∈ a.ids, j < σ.size :=
  (hΓ _ h).1

theorem Ctx.declDec (hΓ : Ctx σ Γ) {a : KDecl} {b : DatatypeDecl} (h : Fact.decl a b ∈ Γ) :
    KDecl.toDecl σ.decode a = b :=
  (hΓ _ h).2

/-- A declaration a node holds is valid. -/
theorem decl_valid_of_view (hI : Inv sem σ) {x : Id} (hx : x < σ.size) {n : Node}
    (hv : σ.view x = n) {dd : KDecl} (h : ∀ j ∈ dd.ids, j ∈ n.children) : KDecl.valid σ dd :=
  fun j hj => valid_of_view hI hx hv (h j hj)

theorem KDecl.mem_lookup_ids {s : native_String} {j : Id} :
    ∀ {dd : KDecl}, j ∈ (dd.lookup s).flatten → j ∈ dd.ids
  | [], h => by simp [KDecl.lookup] at h
  | (s2, d) :: r, h => by
    simp only [KDecl.lookup] at h
    split at h
    · simp only [KDecl.ids, List.map_cons, List.flatten_cons, List.mem_append]; exact .inl h
    · simp only [KDecl.ids, List.map_cons, List.flatten_cons, List.mem_append]
      exact .inr (KDecl.mem_lookup_ids h)

/-- Kairos's `__eo_dd_lookup`. -/
theorem KDecl.lookupDt_holds (s : native_String) {dd : KDecl} {D : DatatypeDecl}
    (q : (Fact.decl dd D).Holds σ) :
    (Fact.dt (KDecl.lookupDt s dd) (__eo_dd_lookup s D)).Holds σ := by
  refine ⟨fun j hj => q.1 j ?_, ?_⟩
  · simp only [KDt.ids, KDecl.lookupDt, List.append_nil] at hj
    exact KDecl.mem_lookup_ids hj
  · exact (KDt.lookupDt_toDt σ.decode s dd).trans
      (congrArg (__eo_dd_lookup s) (q.2 : dd.toDecl σ.decode = D))

/-- Kairos's `__eo_dd_resolve`. -/
theorem KDecl.resolve_holds (s : native_String) {dd : KDecl} {D : DatatypeDecl}
    (q : (Fact.decl dd D).Holds σ) :
    (Fact.dt (KDecl.resolve s dd) (__eo_dd_resolve s D)).Holds σ := by
  refine ⟨fun j hj => q.1 j ?_, ?_⟩
  · simp only [KDt.ids, KDecl.resolve, List.mem_append] at hj
    rcases hj with h | h
    · exact KDecl.mem_lookup_ids h
    · exact h
  · exact (KDt.resolve_toDt σ.decode s dd).trans
      (congrArg (__eo_dd_resolve s) (q.2 : dd.toDecl σ.decode = D))

/-! ## Interning a declaration -/

/-- Compute a value of any representation into a term computation. -/
theorem Sim.stepR {α β : Type} {rep : RepD α β} {m : K α} {k : α → K Id} {b : β} {u : Term}
    (hΓ : Ctx σ Γ) (hm : SimR rep sem σ m b)
    (hk : ∀ r σ', Inv sem σ' → Ctx σ' (⟨rep, r, b⟩ :: Γ) → Sim sem σ' (k r) u) :
    Sim sem σ (m >>= k) u :=
  SimR.to_sim (SimR.step hΓ hm fun r σ' hI hΓ' => SimR.of_sim (hk r σ' hI hΓ'))

theorem SimR.cons_nil (hI : Inv sem σ) : SimR consRep sem σ (Pure.pure []) .unit :=
  SimR.pure hI (by simp [consRep]) rfl

theorem SimR.cons_cons (hI : Inv sem σ) (hΓ : Ctx σ Γ) {t : Id} {T : Term} {c : List Id}
    {C : DatatypeCons} (p1 : Fact.term t T ∈ Γ) (p2 : (⟨consRep, c, C⟩ : Fact) ∈ Γ) :
    SimR consRep sem σ (Pure.pure (t :: c)) (.cons T C) := by
  refine SimR.pure hI (fun j hj => ?_) ?_
  · rcases List.mem_cons.mp hj with rfl | h
    · exact hΓ.valid p1
    · exact (hΓ _ p2).1 j h
  · show KDecl.consToLogos σ.decode (t :: c) = _
    simp only [KDecl.consToLogos]
    exact _root_.congr (congrArg _ (hΓ.dec p1)) (hΓ _ p2).2

theorem SimR.dt_nil (hI : Inv sem σ) : SimR dtListRep sem σ (Pure.pure []) .null :=
  SimR.pure hI (by simp [dtListRep]) rfl

theorem SimR.dt_cons (hI : Inv sem σ) (hΓ : Ctx σ Γ) {c : List Id} {C : DatatypeCons}
    {r : List (List Id)} {R : Datatype} (p1 : (⟨consRep, c, C⟩ : Fact) ∈ Γ)
    (p2 : (⟨dtListRep, r, R⟩ : Fact) ∈ Γ) :
    SimR dtListRep sem σ (Pure.pure (c :: r)) (.sum C R) := by
  refine SimR.pure hI (fun j hj => ?_) ?_
  · simp only [List.flatten_cons, List.mem_append] at hj
    rcases hj with h | h
    · exact (hΓ _ p1).1 j h
    · exact (hΓ _ p2).1 j h
  · show KDecl.dtToLogos σ.decode (c :: r) = _
    simp only [KDecl.dtToLogos]
    exact _root_.congr (congrArg _ (hΓ _ p1).2) (hΓ _ p2).2

theorem SimR.decl_nil (hI : Inv sem σ) : SimR declRep sem σ (Pure.pure []) .nil :=
  SimR.pure hI (by simp [declRep, KDecl.valid, KDecl.ids]) rfl

theorem SimR.decl_cons (hI : Inv sem σ) (hΓ : Ctx σ Γ) {s : native_String}
    {d : List (List Id)} {D : Datatype} {r : KDecl} {R : DatatypeDecl}
    (p1 : (⟨dtListRep, d, D⟩ : Fact) ∈ Γ) (p2 : Fact.decl r R ∈ Γ) :
    SimR declRep sem σ (Pure.pure ((s, d) :: r)) (.cons s D R) := by
  refine SimR.pure hI (fun j hj => ?_) ?_
  · simp only [KDecl.ids, List.map_cons, List.flatten_cons, List.mem_append] at hj
    rcases hj with h | h
    · exact (hΓ _ p1).1 j h
    · exact (hΓ _ p2).1 j h
  · show KDecl.toDecl σ.decode ((s, d) :: r) = _
    simp only [KDecl.toDecl]
    exact _root_.congr (congrArg _ (hΓ _ p1).2) (hΓ _ p2).2

end Kairos
