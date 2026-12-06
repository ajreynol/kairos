/-
Compaction keeps what it renames (`Kairos/Runtime/Compact.lean`).

`compact_spec`: compacting a store `σ` to its first `n0` ids and what the
roots refer to gives a store `τ` with the invariant, the same first `n0` ids,
and a renaming under which every renamed id reads in `τ` as it read in `σ`.
Nothing is proven of the marking: an id it misses is not renamed, and the
caller gives up.
-/
import Kairos.Runtime.Compact
import KairosVerification.Runtime.Monad
import KairosVerification.Runtime.DeclBase

namespace Kairos
open Eo Store

variable {sem : Sem}

/-! ## Renaming a node -/

theorem Node.mapIds?_spec {f : Id → Option Id} {n n' : Node} (h : n.mapIds? f = some n') :
    (∀ j ∈ n'.children, ∃ c ∈ n.children, f c = some j) ∧
      ∀ (d d' : Id → Term), (∀ c ∈ n.children, ∀ j, f c = some j → d' j = d c) →
        n'.toTerm d' = n.toTerm d := by
  cases n <;> simp only [Node.mapIds?, Option.pure_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    first
    | (subst h; exact ⟨fun j hj => by simp [Node.children] at hj, fun _ _ _ => rfl⟩)
    | (obtain ⟨a, ha, rfl⟩ := h
       obtain ⟨h1, h2⟩ := KDecl.mapIds?_spec ha
       exact ⟨fun j hj => by simpa [Node.children] using h1 j (by simpa [Node.children] using hj),
         fun d d' hd => by
           simp only [Node.toTerm, h2 d d' fun c hc => hd c (by simpa [Node.children] using hc)]⟩)
    | (obtain ⟨a, ha, rfl⟩ := h
       refine ⟨fun j hj => ?_, fun d d' hd => ?_⟩
       · simp only [Node.children, List.mem_singleton] at hj; subst hj
         exact ⟨_, by simp [Node.children], ha⟩
       · simp only [Node.toTerm, hd _ (by simp [Node.children]) _ ha])
    | (obtain ⟨a, ha, b, hb, rfl⟩ := h
       refine ⟨fun j hj => ?_, fun d d' hd => ?_⟩
       · simp only [Node.children, List.mem_cons, List.not_mem_nil, or_false] at hj
         rcases hj with rfl | rfl
         · exact ⟨_, by simp [Node.children], ha⟩
         · exact ⟨_, by simp [Node.children], hb⟩
       · simp only [Node.toTerm, hd _ (by simp [Node.children]) _ ha,
           hd _ (by simp [Node.children]) _ hb])
    | (obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
       refine ⟨fun j hj => ?_, fun d d' hd => ?_⟩
       · simp only [Node.children, List.mem_cons, List.not_mem_nil, or_false] at hj
         rcases hj with rfl | rfl | rfl
         · exact ⟨_, by simp [Node.children], ha⟩
         · exact ⟨_, by simp [Node.children], hb⟩
         · exact ⟨_, by simp [Node.children], hc⟩
       · simp only [Node.toTerm, hd _ (by simp [Node.children]) _ ha,
           hd _ (by simp [Node.children]) _ hb, hd _ (by simp [Node.children]) _ hc])

/-! ## Truncating -/

theorem CKey.ids_ckey (p : Nat) (args : List Id) : (ckey p args).ids = args := by
  unfold ckey; split <;> rfl

theorem shrink_map_entry (lists : Array Nat) (n0 l f : Nat)
    (hl : ((lists.shrink n0).map fun g => if g ≤ n0 then g else 0)[l]? = some (f + 1)) :
    l < n0 ∧ lists[l]? = some (f + 1) ∧ f < n0 := by
  rw [Array.getElem?_map] at hl
  cases hg : (lists.shrink n0)[l]? with
  | none => rw [hg] at hl; simp at hl
  | some g =>
    rw [hg] at hl
    simp only [Option.map_some, Option.some.injEq] at hl
    have hlt := (Array.getElem?_eq_some_iff.mp hg).1
    simp only [Array.size_shrink] at hlt
    have hln : l < n0 := Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
    have hll : l < lists.size := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
    have hg' : lists[l]? = some g := by
      rw [← hg, Array.getElem?_eq_getElem (Array.getElem?_eq_some_iff.mp hg).1,
        Array.getElem_shrink, Array.getElem?_eq_getElem hll]
    split at hl
    · subst hl; exact ⟨hln, hg', by omega⟩
    · simp at hl

theorem truncate_spec {σ : Store} {n0 : Nat} (hI : Inv sem σ) (h3 : 3 ≤ n0)
    (hn : n0 ≤ σ.size) :
    Inv sem (truncate n0 σ) ∧ (truncate n0 σ).size = n0 ∧ Extends (truncate n0 σ) σ := by
  obtain ⟨nodes, heads, next, cache, lists⟩ := σ
  have hs : next.size = nodes.size := hI.next_size
  simp only [Store.size] at hn
  -- the nodes kept, and the table rebuilt over them
  have hsz : (nodes.shrink n0).size = n0 := by rw [Array.size_shrink]; omega
  have hget : ∀ i, (nodes.shrink n0)[i]? = if i < n0 then nodes[i]? else none := by
    intro i
    by_cases hi : i < n0
    · have h1 : i < (nodes.shrink n0).size := by omega
      rw [Array.getElem?_eq_getElem h1, Array.getElem_shrink, Array.getElem?_eq_getElem (by omega)]
      simp [hi]
    · simp only [hi, ↓reduceIte]; apply Array.getElem?_eq_none; omega
  have hL0 : Linked (nodes.shrink n0) (Array.replicate (bucketsFor n0) 0) (next.shrink n0) 3 := by
    refine ⟨by
      rw [Array.size_replicate]; unfold bucketsFor
      exact Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _), ?_, ?_⟩
    · intro k
      simp only [getElem!_def, Array.getElem?_replicate]
      split
      · rename_i h; split at h <;> simp at h; simp [← h]
      · simp
    · intro i h1 h2; omega
  have hR := rehash_linked (nodes := nodes.shrink n0) 3 hL0 (by decide) (by omega)
    (by rw [hsz, Array.size_shrink, hs]; omega)
  have htsz : (truncate n0 ⟨nodes, heads, next, cache, lists⟩).size = n0 := hsz
  have hE : Extends (truncate n0 ⟨nodes, heads, next, cache, lists⟩) ⟨nodes, heads, next, cache, lists⟩ :=
    ⟨by rw [htsz]; exact hn, fun i hi => by
      rw [htsz] at hi
      show nodes[i]? = (nodes.shrink n0)[i]?
      rw [hget]; simp [hi]⟩
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, htsz, hE⟩
  · simp only [truncate, hget]; simp [show 0 < n0 by omega]; exact hI.stuck0
  · simp only [truncate, hget]; simp [show 1 < n0 by omega]; exact hI.true1
  · simp only [truncate, hget]; simp [show 2 < n0 by omega]; exact hI.false2
  · exact hR.2
  · exact hR.1
  · intro m i j hi hj
    simp only [truncate, hget] at hi hj
    split at hi <;> split at hj <;> simp_all
    exact hI.uniq m i j hi hj
  · intro i m hm j hj
    simp only [truncate, hget] at hm
    split at hm
    · exact hI.wf i m hm j hj
    · simp at hm
  · intro p args r hr
    simp only [truncate] at hr
    rw [Std.HashMap.getElem?_filter'] at hr
    simp only [Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, CKey.ids_ckey] at hr
    obtain ⟨hc, hr0, hargs⟩ := hr
    obtain ⟨_, _, hsem⟩ := hI.cache p args r hc
    have hsz' := htsz
    refine ⟨by rw [hsz']; exact hr0, fun a ha => by rw [hsz']; exact hargs a ha, ?_⟩
    rw [← decode_extends hE r (by rw [hsz']; exact hr0),
      List.map_congr_left (fun a ha => (decode_extends hE a (by rw [hsz']; exact hargs a ha)).symm)]
    exact hsem
  · intro l f hl
    obtain ⟨hln, hg', hfn⟩ := shrink_map_entry lists n0 l f hl
    obtain ⟨_, _, hf0, hok⟩ := hI.lists l f hg'
    refine ⟨by rw [htsz]; exact hln, by rw [htsz]; exact hfn, hf0, ?_⟩
    rw [← decode_extends hE f (by rw [htsz]; exact hfn), ← decode_extends hE l (by rw [htsz]; exact hln)]
    exact hok

/-! ## Copying -/

/-- What a renaming `map` (indexed by `id - n0`, 0 for none) says: each id it
gives reads in `τ` as the id it renames read in `σ`. -/
def MapOk (σ τ : Store) (n0 : Nat) (map : Array Id) : Prop :=
  ∀ k, map[k]! ≠ 0 → map[k]! < τ.size ∧ τ.decode map[k]! = σ.decode (n0 + k)

/-- `τ` reads the first `n0` ids as `σ` does. -/
def SamePrefix (σ τ : Store) (n0 : Nat) : Prop :=
  n0 ≤ τ.size ∧ ∀ c, c < n0 → τ.decode c = σ.decode c

theorem SamePrefix.mono {σ τ τ' : Store} {n0 : Nat} (h : SamePrefix σ τ n0)
    (hE : Extends τ τ') : SamePrefix σ τ' n0 :=
  ⟨Nat.le_trans h.1 hE.size_le, fun c hc => by
    rw [decode_extends hE c (Nat.lt_of_lt_of_le hc h.1)]; exact h.2 c hc⟩

theorem MapOk.mono {σ τ τ' : Store} {n0 : Nat} {map : Array Id} (h : MapOk σ τ n0 map)
    (hE : Extends τ τ') : MapOk σ τ' n0 map := fun k hk =>
  have h' := h k hk
  ⟨Nat.lt_of_lt_of_le h'.1 hE.size_le, by rw [decode_extends hE _ h'.1]; exact h'.2⟩

theorem rename_spec {σ τ : Store} {n0 : Nat} {map : Array Id} (hP : SamePrefix σ τ n0)
    (hM : MapOk σ τ n0 map) {c c' : Id} (h : rename n0 map c = some c') :
    c' < τ.size ∧ τ.decode c' = σ.decode c := by
  unfold rename at h
  split at h
  · rename_i hc
    cases h
    exact ⟨Nat.lt_of_lt_of_le hc hP.1, hP.2 c hc⟩
  · rename_i hc
    dsimp only at h
    split at h
    · cases h
    · rename_i h0
      cases h
      have := hM (c - n0) h0
      rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hc)] at this
      exact this

theorem copyLive_spec {σ : Store} {n0 : Nat} (hIσ : Inv sem σ) :
    ∀ (todo : List (Id × Node)) (map : Array Id) {τ : Store},
      (∀ e ∈ todo, n0 ≤ e.1 ∧ σ.nodes[e.1]? = some e.2) →
      Inv sem τ → SamePrefix σ τ n0 → MapOk σ τ n0 map →
      Ok (copyLive n0 todo map) τ (fun map' τ' =>
        Inv sem τ' ∧ Extends τ τ' ∧ MapOk σ τ' n0 map')
  | [], map, τ, _, hI, _, hM => ⟨hI, Extends.refl τ, hM⟩
  | (i, n) :: todo, map, τ, htodo, hI, hP, hM => by
    unfold copyLive
    split
    · exact Ok.throw
    · rename_i n' hn'
      have hspec := Node.mapIds?_spec hn'
      have hc : ∀ j ∈ n'.children, j < τ.size := fun j hj => by
        obtain ⟨c, _, hc⟩ := hspec.1 j hj
        exact (rename_spec hP hM hc).1
      apply Ok.bind
      apply Ok.mono (intern_sim hI hc)
      intro r τ1 ⟨hI1, hE1, hr, hd⟩
      obtain ⟨hi0, hin⟩ := htodo (i, n) (.head _)
      have hiσ : i < σ.size := (Array.getElem?_eq_some_iff.mp hin).1
      -- `r` reads as `i` did
      have hdr : τ1.decode r = σ.decode i := by
        rw [hd, decode_view hIσ hiσ]
        have hv : σ.view i = n := by simp [Store.view, hin]
        rw [hv]
        apply hspec.2
        intro c _ j hj
        exact (rename_spec hP hM hj).2
      refine Ok.mono (copyLive_spec hIσ todo _ (fun e he => htodo e (.tail _ he)) hI1
        (hP.mono hE1) ?_) fun map' τ' ⟨hI', hE', hM'⟩ => ⟨hI', hE1.trans hE', hM'⟩
      intro k hk
      by_cases hki : k = i - n0
      · subst hki
        by_cases hb : i - n0 < map.size
        · rw [Array.getElem!_set!_self map _ _ hb] at hk ⊢
          refine ⟨hr, ?_⟩
          rw [hdr, Nat.add_sub_cancel' hi0]
        · have : (map.set! (i - n0) r) = map := by
            simp [Array.set!, Array.setIfInBounds, hb]
          rw [this] at hk ⊢
          exact (hM.mono hE1) _ hk
      · rw [Array.getElem!_set!_ne map _ _ _ (Ne.symm hki)] at hk ⊢
        exact (hM.mono hE1) _ hk

theorem collectLive_spec (nodes : Array Node) (n0 : Nat) (live : Array Bool) :
    ∀ (k : Nat) (acc : List (Id × Node)), (∀ e ∈ acc, n0 ≤ e.1 ∧ nodes[e.1]? = some e.2) →
      ∀ e ∈ collectLive nodes n0 live k acc, n0 ≤ e.1 ∧ nodes[e.1]? = some e.2
  | 0, acc, h => h
  | k + 1, acc, h => by
    unfold collectLive
    apply collectLive_spec nodes n0 live k
    split
    · rename_i n hn
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨Nat.le_add_right _ _, hn⟩
      · exact h e he
    · exact h

/-- **Compaction keeps what it renames.** -/
theorem compact_spec {σ : Store} {n0 : Nat} (roots : Array Id) (hI : Inv sem σ) (h3 : 3 ≤ n0)
    (hn : n0 ≤ σ.size) :
    Ok (compact n0 roots) σ (fun map τ =>
      Inv sem τ ∧ SamePrefix σ τ n0 ∧ (∀ i, i < n0 → τ.nodes[i]? = σ.nodes[i]?) ∧
        ∀ c c', rename n0 map c = some c' → c' < τ.size ∧ τ.decode c' = σ.decode c) := by
  obtain ⟨hIt, hst, hEt⟩ := truncate_spec hI h3 hn
  have hPt : SamePrefix σ (truncate n0 σ) n0 :=
    ⟨by rw [hst]; exact Nat.le_refl _, fun c hc => (decode_extends hEt c (by rw [hst]; exact hc)).symm⟩
  have hM0 : ∀ sz, MapOk σ (truncate n0 σ) n0 (Array.replicate sz 0) := by
    intro sz k hk
    simp [getElem!_def, Array.getElem?_replicate] at hk
    split at hk <;> simp_all
  show Ok (copyLive n0 _ _) (truncate n0 σ) _
  refine Ok.mono (copyLive_spec hI _ _
    (collectLive_spec σ.nodes n0 _ _ [] (fun _ he => by simp at he)) hIt hPt (hM0 _))
    fun map τ ⟨hIτ, hE, hM⟩ => ⟨hIτ, hPt.mono hE, fun i hi => ?_,
      fun c c' h => rename_spec (hPt.mono hE) hM h⟩
  rw [hE.same i (by rw [hst]; exact hi)]
  exact (hEt.same i (by rw [hst]; exact hi)).symm

end Kairos
