module

public import FrontierDepth.Process

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FrontierDepth

variable {A V : Type} [Fintype A] [Fintype V] {H : SimpleGraph A} {G : SimpleGraph V}
  {s : A → ℕ} {k t : ℕ} {b : Bool} {f : A → V}

variable {S : Finset A} {T : Finset V}

omit [Fintype A] in
theorem Occurs.outside (h : Occurs H s k b G f) (x : A) : f x ∉ core G k :=
  (mem_frontier.mp (h.front x)).1

omit [Fintype A] in
theorem Occurs.count_le (h : Occurs H s k b G f) (c : core G k ⊆ T)
    (sub : ∀ y ∈ S, f y ∈ T) (x : A) : s x + count H S x ≤ count G T (f x) := by
  let U := (core G k).filter (G.Adj (f x))
  let Y := S.filter (H.Adj x)
  have disj : Disjoint U (Y.image f) := by
    apply disjoint_left.mpr
    intro z u v
    obtain ⟨y,_,rfl⟩ := mem_image.mp v
    exact h.outside y (mem_filter.mp u).1
  have le : U ∪ Y.image f ⊆ T.filter (G.Adj (f x)) := by
    intro z hz
    rcases mem_union.mp hz with u | v
    · exact mem_filter.mpr ⟨c (mem_filter.mp u).1,(mem_filter.mp u).2⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp v
      obtain ⟨ys,a⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨sub y ys,h.edges _ _ a⟩
  have size := card_le_card le
  rw [card_union_of_disjoint disj,card_image_of_injective Y h.inj] at size
  exact (Nat.add_le_add_right (h.support x) _).trans size

theorem Occurs.lift (h : Occurs H s k b G f) {j : ℕ} (jk : j ≤ k) {x : A}
    (u : x ∈ weighted H s j) : f x ∈ core G j := by
  let S := weighted H s j
  have p : Pass G 0 j (core G k ∪ S.image f) := by
    intro z hz
    simp only [Pi.zero_apply,zero_add]
    rcases mem_union.mp hz with v | v
    · exact (jk.trans (core_count v)).trans (count_mono G z subset_union_left)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp v
      exact (weighted_pass H s j y hy).trans
        (h.count_le subset_union_left (fun _ hw ↦ mem_union_right _ (mem_image_of_mem f hw)) y)
  exact p.subset (mem_union_right _ (mem_image_of_mem f u))

theorem Occurs.survive (h : Occurs H s k b G f) (r : ℕ) :
    ∀ x ∈ survivors H s k b r, f x ∈ survivors G 0 k false r := by
  induction r with
  | zero =>
    intro x u
    change x ∈ start H s k b at u
    change f x ∈ core G (k - 1)
    unfold start at u
    split at u
    · exact h.shell (by assumption) x
    · exact h.lift (by omega) u
  | succ r ih =>
    intro x u
    obtain ⟨mem,le⟩ := mem_step.mp u
    apply mem_step.mpr
    refine ⟨ih x mem,?_⟩
    simp only [Pi.zero_apply,zero_add]
    exact le.trans (h.count_le (weighted_retained ..) ih x)

/-- An occurrence forces an empty weighted target and preserves pattern
    survivors at every round. `thm:comparison` -/
theorem comparison (h : Occurs H s k b G f) :
    weighted H s k = ∅ ∧
    (∀ r x, x ∈ survivors H s k b r → f x ∈ survivors G 0 k false r) ∧
    duration H s k b ≤ rounds G k := by
  have w : weighted H s k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun x u ↦ h.outside x (h.lift le_rfl u)
  refine ⟨w,h.survive, duration_le ?_⟩
  rw [w]
  apply eq_empty_iff_forall_notMem.mpr
  intro x u
  have v := h.survive (rounds G k) x u
  rw [rounds,stabilizes] at v
  exact h.outside x v

end FrontierDepth
