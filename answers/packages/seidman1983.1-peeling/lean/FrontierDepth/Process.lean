module

public import FrontierDepth.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FrontierDepth

variable {A V : Type} [Fintype A] [Fintype V] {H : SimpleGraph A} {G : SimpleGraph V}
  {s : A → ℕ} {k t : ℕ} {b : Bool} {f : A → V}

variable {S T : Finset A} {x : A} {r : ℕ}

omit [Fintype A] in
theorem count_mono (H : SimpleGraph A) (x : A) (h : S ⊆ T) :
    count H S x ≤ count H T x :=
  card_le_card (filter_subset_filter _ h)

omit [Fintype A] in
theorem mem_step : x ∈ step H s k S ↔ x ∈ S ∧ k ≤ s x + count H S x := mem_filter

omit [Fintype A] in
theorem step_mono (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (h : S ⊆ T) :
    step H s k S ⊆ step H s k T := by
  intro x hx
  obtain ⟨u,v⟩ := mem_step.mp hx
  exact mem_step.mpr ⟨h u, v.trans (Nat.add_le_add_left (count_mono H x h) _)⟩

omit [Fintype A] in
theorem pass_iff : Pass H s k S ↔ step H s k S = S := by
  constructor
  · intro p
    exact Subset.antisymm (filter_subset _ _) (fun x hx ↦ mem_step.mpr ⟨hx,p x hx⟩)
  · intro h x hx
    exact (mem_step.mp (h.symm ▸ hx : x ∈ step H s k S)).2

theorem mem_weighted : x ∈ weighted H s k ↔ ∃ S, x ∈ S ∧ Pass H s k S := by
  simp [weighted]

theorem Pass.subset (p : Pass H s k S) : S ⊆ weighted H s k :=
  fun _ hx ↦ mem_weighted.mpr ⟨S,hx,p⟩

theorem weighted_pass (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) :
    Pass H s k (weighted H s k) := by
  intro x hx
  obtain ⟨S,hx,p⟩ := mem_weighted.mp hx
  exact (p x hx).trans (Nat.add_le_add_left (count_mono H x p.subset) _)

theorem weighted_mono {j : ℕ} (h : j ≤ k) : weighted H s k ⊆ weighted H s j := by
  have ok : Pass H s j (weighted H s k) := fun x hx ↦ h.trans (weighted_pass H s k x hx)
  exact ok.subset

theorem core_count {v : V} (h : v ∈ core G k) : k ≤ count G (core G k) v := by
  simpa [core] using weighted_pass G 0 k v h

theorem mem_frontier {v : V} :
    v ∈ frontier G k ↔ v ∉ core G k ∧ 0 < count G (core G k) v := by
  simp [frontier]

theorem weighted_retained (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (b : Bool) (r : ℕ) :
    weighted H s k ⊆ survivors H s k b r := by
  induction r with
  | zero =>
    change weighted H s k ⊆ start H s k b
    unfold start
    split
    · exact subset_univ _
    · exact weighted_mono (by omega)
  | succ r ih =>
    have h := step_mono H s k ih
    rw [pass_iff.mp (weighted_pass H s k)] at h
    exact h

private lemma card_bound (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (b : Bool) (r : ℕ) :
    survivors H s k b r = weighted H s k ∨
    #(survivors H s k b r) + r ≤ #(start H s k b) := by
  induction r with
  | zero => exact Or.inr le_rfl
  | succ r ih =>
    change step H s k (survivors H s k b r) = _ ∨
      #(step H s k (survivors H s k b r)) + (r + 1) ≤ _
    by_cases h : survivors H s k b r = weighted H s k
    · exact Or.inl (by rw [h,pass_iff.mp (weighted_pass H s k)])
    have d : step H s k (survivors H s k b r) ⊂ survivors H s k b r := by
      have m : step H s k (survivors H s k b r) ⊆ survivors H s k b r := filter_subset _ _
      refine ⟨m,fun n ↦ h ?_⟩
      have p := pass_iff.mpr (Subset.antisymm m n)
      exact Subset.antisymm p.subset (weighted_retained ..)
    have := card_lt_card d
    have := ih.resolve_left h
    right
    omega

/-- Deletion rounds reach the largest passing set in either initial state.
    `lem:stability` -/
theorem stabilizes (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (b : Bool) :
    survivors H s k b (duration H s k b) = weighted H s k := by
  apply Nat.sInf_mem (s := {r | survivors H s k b r = weighted H s k})
  refine ⟨#(start H s k b) + 1, ?_⟩
  exact (card_bound H s k b _).resolve_right (by omega)

theorem duration_le (h : survivors H s k b r = weighted H s k) :
    duration H s k b ≤ r :=
  Nat.sInf_le (s := {j | survivors H s k b j = weighted H s k}) h

theorem duration_eq (h : ∀ j, survivors H s k b j = weighted H s k ↔ r ≤ j) :
    duration H s k b = r :=
  le_antisymm (duration_le ((h r).mpr le_rfl)) ((h _).mp (stabilizes ..))

theorem weighted_none (w : weighted H s k = ∅) (x : A) : s x < k := by
  by_contra! bad
  have p : Pass H s k {x} := by
    intro y hy
    obtain rfl := mem_singleton.mp hy
    omega
  have v := p.subset (mem_singleton_self x)
  simp [w] at v

end FrontierDepth
