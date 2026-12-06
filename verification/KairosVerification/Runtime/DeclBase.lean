/-
How Kairos's datatype declarations (`Kairos/Runtime/Decl.lean`) read as
Logos's: the reading depends only on how their ids read, it is injective when
that is, and Kairos's `lookup` and `resolve` are Logos's `__eo_dd_lookup` and
`__eo_dd_resolve`.
-/
import Kairos.Runtime.Decl

namespace Kairos
open Eo SmtEval

namespace KDecl

variable {d d' : Id → Term}

theorem consToLogos_congr : ∀ {c : List Id}, (∀ j ∈ c, d j = d' j) →
    consToLogos d c = consToLogos d' c
  | [], _ => rfl
  | T :: c, h => by
    simp only [consToLogos, h T (by simp),
      consToLogos_congr (c := c) fun j hj => h j (by simp [hj])]

theorem dtToLogos_congr : ∀ {cs : List (List Id)}, (∀ j ∈ cs.flatten, d j = d' j) →
    dtToLogos d cs = dtToLogos d' cs
  | [], _ => rfl
  | c :: r, h => by
    simp only [dtToLogos, consToLogos_congr (c := c) fun j hj => h j (by simp [hj]),
      dtToLogos_congr (cs := r) fun j hj => h j (by simp_all)]

theorem toDecl_congr : ∀ {dd : KDecl}, (∀ j ∈ dd.ids, d j = d' j) →
    dd.toDecl d = dd.toDecl d'
  | [], _ => rfl
  | (s, dt) :: r, h => by
    simp only [toDecl, dtToLogos_congr (cs := dt) fun j hj => h j (by simp_all [ids]),
      toDecl_congr (dd := r) fun j hj => h j (by simp_all [ids])]

theorem consToLogos_inj : ∀ {x y : List Id},
    (∀ a ∈ x, ∀ b ∈ y, d a = d b → a = b) → consToLogos d x = consToLogos d y → x = y
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [consToLogos] at h
  | _ :: _, [], _, h => by simp [consToLogos] at h
  | a :: x, b :: y, hinj, h => by
    simp only [consToLogos, DatatypeCons.cons.injEq] at h
    rw [hinj a (by simp) b (by simp) h.1,
      consToLogos_inj (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb])) h.2]

theorem dtToLogos_inj : ∀ {x y : List (List Id)},
    (∀ a ∈ x.flatten, ∀ b ∈ y.flatten, d a = d b → a = b) →
      dtToLogos d x = dtToLogos d y → x = y
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [dtToLogos] at h
  | _ :: _, [], _, h => by simp [dtToLogos] at h
  | a :: x, b :: y, hinj, h => by
    simp only [dtToLogos, Datatype.sum.injEq] at h
    rw [consToLogos_inj (fun u hu v hv => hinj u (by simp [hu]) v (by simp [hv])) h.1,
      dtToLogos_inj (fun u hu v hv => hinj u (by simp_all) v (by simp_all)) h.2]

theorem toDecl_inj : ∀ {x y : KDecl},
    (∀ a ∈ x.ids, ∀ b ∈ y.ids, d a = d b → a = b) → x.toDecl d = y.toDecl d → x = y
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [toDecl] at h
  | _ :: _, [], _, h => by simp [toDecl] at h
  | (s, a) :: x, (t, b) :: y, hinj, h => by
    simp only [toDecl, DatatypeDecl.cons.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    rw [dtToLogos_inj (fun u hu v hv => hinj u (by simp_all [ids]) v (by simp_all [ids])) h1,
      toDecl_inj (fun u hu v hv => hinj u (by simp_all [ids]) v (by simp_all [ids])) h2]

theorem lookup_toLogos (s : native_String) :
    ∀ dd : KDecl, dtToLogos d (dd.lookup s) = __eo_dd_lookup s (dd.toDecl d)
  | [] => by simp [lookup, toDecl, dtToLogos, __eo_dd_lookup]
  | (s2, dt) :: r => by
    simp only [lookup, toDecl, __eo_dd_lookup, native_ite, native_streq]
    by_cases h : s = s2
    · simp [h]
    · simp [h, lookup_toLogos s r]

/-! ## Renaming the ids -/

/-- Two lists related elementwise. -/
inductive Forall2 {α β : Type} (r : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 r [] []
  | cons {a b l l'} : r a b → Forall2 r l l' → Forall2 r (a :: l) (b :: l')

theorem mapM_some {α β : Type} {g : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM g = some l' → Forall2 (fun a b => g a = some b) l l'
  | [], l', h => by simp at h; subst h; exact .nil
  | a :: l, l', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, r, hr, rfl⟩ := h
    exact .cons hb (mapM_some hr)

theorem cons_rename {f : Id → Option Id} : ∀ {c c' : List Id},
    Forall2 (fun a b => f a = some b) c c' →
    (∀ j ∈ c', ∃ x ∈ c, f x = some j) ∧
      ((∀ x ∈ c, ∀ j, f x = some j → d' j = d x) → consToLogos d' c' = consToLogos d c)
  | _, _, .nil => ⟨by simp, fun _ => rfl⟩
  | _, _, .cons (a := a) (b := b) hab hr => by
    obtain ⟨i1, i2⟩ := cons_rename hr
    refine ⟨fun j hj => ?_, fun hd => ?_⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨a, by simp, hab⟩
      · obtain ⟨x, hx, e⟩ := i1 j hj; exact ⟨x, by simp [hx], e⟩
    · simp only [consToLogos, hd a (by simp) b hab, i2 fun x hx j e => hd x (by simp [hx]) j e]

theorem dt_rename {f : Id → Option Id} : ∀ {c c' : List (List Id)},
    Forall2 (fun a b => a.mapM f = some b) c c' →
    (∀ j ∈ c'.flatten, ∃ x ∈ c.flatten, f x = some j) ∧
      ((∀ x ∈ c.flatten, ∀ j, f x = some j → d' j = d x) → dtToLogos d' c' = dtToLogos d c)
  | _, _, .nil => ⟨by simp, fun _ => rfl⟩
  | _, _, .cons (a := a) (b := b) hab hr => by
    obtain ⟨i1, i2⟩ := dt_rename hr
    obtain ⟨k1, k2⟩ := cons_rename (d := d) (d' := d') (mapM_some hab)
    refine ⟨fun j hj => ?_, fun hd => ?_⟩
    · simp only [List.flatten_cons, List.mem_append] at hj
      rcases hj with hj | hj
      · obtain ⟨x, hx, e⟩ := k1 j hj; exact ⟨x, by simp [hx], e⟩
      · obtain ⟨x, hx, e⟩ := i1 j hj
        exact ⟨x, List.mem_append.mpr (.inr hx), e⟩
    · simp only [dtToLogos, k2 fun x hx j e => hd x (by simp [hx]) j e,
        i2 fun x hx j e => hd x (List.mem_append.mpr (.inr hx)) j e]

theorem decl_rename {f : Id → Option Id} : ∀ {c c' : KDecl},
    Forall2 (fun a b => mapEntry f a = some b) c c' →
    (∀ j ∈ ids c', ∃ x ∈ ids c, f x = some j) ∧
      ((∀ x ∈ ids c, ∀ j, f x = some j → d' j = d x) → toDecl d' c' = toDecl d c)
  | _, _, .nil => ⟨by simp [ids], fun _ => rfl⟩
  | _, _, .cons (a := (s, dt)) (b := b) (l := l) hab hr => by
    simp only [mapEntry, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hab
    obtain ⟨dt', hdt, rfl⟩ := hab
    obtain ⟨i1, i2⟩ := decl_rename hr
    obtain ⟨k1, k2⟩ := dt_rename (d := d) (d' := d') (mapM_some hdt)
    refine ⟨fun j hj => ?_, fun hd => ?_⟩
    · simp only [ids, List.map_cons, List.flatten_cons, List.mem_append] at hj ⊢
      rcases hj with hj | hj
      · obtain ⟨x, hx, e⟩ := k1 j hj; exact ⟨x, .inl hx, e⟩
      · obtain ⟨x, hx, e⟩ := i1 j hj; exact ⟨x, .inr hx, e⟩
    · have m : ∀ x, x ∈ dt.flatten ∨ x ∈ ids l → x ∈ ids ((s, dt) :: l) := fun x hx => by
        simp only [ids, List.map_cons, List.flatten_cons, List.mem_append] at hx ⊢; exact hx
      simp only [toDecl, k2 fun x hx j e => hd x (m x (.inl hx)) j e,
        i2 fun x hx j e => hd x (m x (.inr hx)) j e]

/-! ## Ordering -/

theorem cons_cmp {c : Id → Id → Ordering} : ∀ {x y : List Id},
    (∀ i ∈ x, ∀ j, c i j = termCmp (d i) (d j)) →
      lexCmp c x y = datatypeConsCmp (consToLogos d x) (consToLogos d y)
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: x, b :: y, h => by
    simp only [lexCmp, consToLogos, datatypeConsCmp, h a (by simp) b]
    generalize termCmp (d a) (d b) = o
    cases o <;> simp only [cons_cmp (x := x) (y := y) fun i hi => h i (by simp [hi])]

theorem dt_cmp {c : Id → Id → Ordering} : ∀ {x y : List (List Id)},
    (∀ i ∈ x.flatten, ∀ j, c i j = termCmp (d i) (d j)) →
      lexCmp (lexCmp c) x y = datatypeCmp (dtToLogos d x) (dtToLogos d y)
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: x, b :: y, h => by
    simp only [lexCmp, dtToLogos, datatypeCmp,
      cons_cmp (x := a) (y := b) fun i hi => h i (by simp [hi])]
    generalize datatypeConsCmp _ _ = o
    cases o <;> simp only [dt_cmp (x := x) (y := y) fun i hi => h i (by simp_all)]

/-- Kairos's order on declarations is Logos's, when it is on their ids. -/
theorem cmp_spec {c : Id → Id → Ordering} : ∀ {x y : KDecl},
    (∀ i ∈ x.ids, ∀ j, c i j = termCmp (d i) (d j)) →
      KDecl.cmp c x y = datatypeDeclCmp (x.toDecl d) (y.toDecl d)
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | (s, a) :: x, (t, b) :: y, h => by
    have h1 : ∀ i ∈ a.flatten, ∀ j, c i j = termCmp (d i) (d j) := fun i hi =>
      h i (by simp only [ids, List.map_cons, List.flatten_cons, List.mem_append]; exact .inl hi)
    have h2 : ∀ i ∈ ids x, ∀ j, c i j = termCmp (d i) (d j) := fun i hi =>
      h i (by simp only [ids, List.map_cons, List.flatten_cons, List.mem_append]; exact .inr hi)
    simp only [KDecl.cmp, lexCmp, toDecl, datatypeDeclCmp]
    generalize stringCmp s t = o
    cases o <;> simp only [dt_cmp (x := a) (y := b) h1]
    generalize datatypeCmp _ _ = o
    cases o <;> simp only [← cmp_spec (x := x) (y := y) h2, KDecl.cmp]

/-- Renaming a declaration's ids keeps how it reads. -/
theorem mapIds?_spec {f : Id → Option Id} {dd dd' : KDecl} (h : dd.mapIds? f = some dd') :
    (∀ j ∈ dd'.ids, ∃ c ∈ dd.ids, f c = some j) ∧
      ∀ (d d' : Id → Term), (∀ c ∈ dd.ids, ∀ j, f c = some j → d' j = d c) →
        dd'.toDecl d' = dd.toDecl d :=
  ⟨(decl_rename (d := fun _ => Term.Stuck) (d' := fun _ => Term.Stuck) (mapM_some h)).1,
    fun _ _ hd => (decl_rename (mapM_some h)).2 hd⟩

end KDecl

namespace KDt

theorem lookupDt_toDt (d : Id → Term) (s : native_String) (dd : KDecl) :
    (KDecl.lookupDt s dd).toDt d = __eo_dd_lookup s (dd.toDecl d) := by
  simp [KDecl.lookupDt, toDt, KDecl.lookup_toLogos]

theorem resolve_toDt (d : Id → Term) (s : native_String) (dd : KDecl) :
    (KDecl.resolve s dd).toDt d = __eo_dd_resolve s (dd.toDecl d) := by
  simp [KDecl.resolve, toDt, KDecl.lookup_toLogos, __eo_dd_resolve]

/-- A field type, read resolved against `r`. -/
def fieldRes (d : Id → Term) : Option KDecl → Term → Term
  | some dd, .DatatypeTypeRef s => .DatatypeType s (dd.toDecl d)
  | _, t => t

/-- A constructor, read resolved against `r`. -/
def consRes (d : Id → Term) (r : Option KDecl) (c : List Id) : DatatypeCons :=
  match r with
  | none => KDecl.consToLogos d c
  | some dd => __eo_dtc_resolve (KDecl.consToLogos d c) (dd.toDecl d)

theorem toDt_nil {d : Id → Term} {r : Option KDecl} : toDt d ⟨[], r⟩ = .null := by
  cases r <;> simp [toDt, KDecl.dtToLogos, __eo_dt_resolve]

theorem toDt_cons {d : Id → Term} {r : Option KDecl} {c : List Id} {cs : List (List Id)} :
    toDt d ⟨c :: cs, r⟩ = .sum (consRes d r c) (toDt d ⟨cs, r⟩) := by
  cases r <;> simp [toDt, consRes, KDecl.dtToLogos, __eo_dt_resolve]

theorem consRes_nil {d : Id → Term} {r : Option KDecl} : consRes d r [] = .unit := by
  cases r <;> simp [consRes, KDecl.consToLogos, __eo_dtc_resolve]

theorem consRes_cons {d : Id → Term} {r : Option KDecl} {T : Id} {c : List Id} :
    consRes d r (T :: c) = .cons (fieldRes d r (d T)) (consRes d r c) := by
  cases r with
  | none => rfl
  | some dd =>
    simp only [consRes, KDecl.consToLogos]
    generalize d T = t
    cases t <;> simp [__eo_dtc_resolve, fieldRes]

theorem toDt_congr {d d' : Id → Term} {t : KDt} (h : ∀ j ∈ t.ids, d j = d' j) :
    t.toDt d = t.toDt d' := by
  rcases t with ⟨cs, _ | dd⟩
  · simp only [toDt]
    exact KDecl.dtToLogos_congr fun j hj => h j (by simp [ids, hj])
  · simp only [toDt]
    rw [KDecl.dtToLogos_congr (cs := cs) fun j hj => h j (by simp [ids, hj]),
      KDecl.toDecl_congr (dd := dd) fun j hj => h j (by simp [ids, hj])]

end KDt

end Kairos
