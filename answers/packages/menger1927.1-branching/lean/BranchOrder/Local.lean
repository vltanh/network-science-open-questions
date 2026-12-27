module

public import BranchOrder.Components

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace BranchOrder


variable {X : Type} [TopologicalSpace X] {U A B C : Set X}

/-- A clopen partition of the closure of U, in ambient notation. -/
structure Cut (U A B : Set X) : Prop where
  left : IsClosed A
  right : IsClosed B
  sep : Disjoint A B
  parts : A ∪ B = closure U

theorem Cut.nhds (h : Cut U A B) {x : X} (hx : x ∈ A) (m : U ∈ 𝓝 x) : A ∈ 𝓝 x := by
  have mem := h.right.isOpen_compl.mem_nhds (disjoint_left.mp h.sep hx)
  refine Filter.mem_of_superset (Filter.inter_mem m mem) ?_
  rintro y ⟨yU, yB⟩
  exact ((show y ∈ A ∪ B by rw [h.parts]; exact subset_closure yU).resolve_right yB)

theorem Cut.border (h : Cut U A B) : frontier A ⊆ frontier U := by
  intro x hx
  have a := h.left.frontier_subset hx
  refine ⟨by rw [← h.parts]; exact Or.inl a, fun m => hx.2 ?_⟩
  exact mem_interior_iff_mem_nhds.mpr (h.nhds a (mem_interior_iff_mem_nhds.mp m))

theorem Cut.split (h : Cut U A B) {C D : Set X} (cl : IsClosed C) (dl : IsClosed D)
    (cover : A ⊆ C ∪ D) (dis : A ∩ (C ∩ D) = ∅) : Cut U (A ∩ C) (B ∪ (A ∩ D)) := by
  refine ⟨h.left.inter cl, h.right.union (h.left.inter dl), ?_, ?_⟩
  · rw [disjoint_union_right]
    exact ⟨h.sep.mono_left inter_subset_left, disjoint_left.mpr fun x a b =>
      (show x ∈ A ∩ (C ∩ D) from ⟨a.1, a.2, b.2⟩) |> fun e => (show x ∈ (∅ : Set X) by
        rw [← dis]; exact e).elim⟩
  · rw [← h.parts]
    ext x
    simp only [mem_union, mem_inter_iff]
    have : x ∈ A → x ∈ C ∨ x ∈ D := fun a => cover a
    tauto

/-- Indices of the boundary pieces that meet A. -/
def hit {n : ℕ} (R : Fin n → Set X) (A : Set X) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (R i ∩ A).Nonempty)

theorem strict_hit [ConnectedSpace X] {n : ℕ} (R : Fin n → Set X)
    (con : ∀ i, IsPreconnected (R i)) (cov : frontier U ⊆ ⋃ i, R i)
    (span : ⋃ i, R i ⊆ closure U)
    {C D : Set X} (h : Cut U A B) (cl : IsClosed C) (dl : IsClosed D)
    (cover : A ⊆ C ∪ D) (dis : A ∩ (C ∩ D) = ∅)
    (c : (A ∩ C).Nonempty) (d : (A ∩ D).Nonempty) : hit R (A ∩ C) ⊂ hit R A := by
  have smaller : hit R (A ∩ C) ⊆ hit R A := by
    intro i hi
    obtain ⟨y, hr, ha, _⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hr, ha⟩
  have u := h.split cl dl cover dis
  have v := h.split dl cl (by rwa [union_comm]) (by rwa [inter_comm D C])
  have proper : A ∩ D ≠ univ := by
    intro e
    obtain ⟨x, hx⟩ := c
    exact disjoint_left.mp u.sep hx (Or.inr (by rw [e]; exact mem_univ _))
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨d, proper⟩
  have mem := cov (v.border hx)
  rw [mem_iUnion] at mem
  obtain ⟨i, ri⟩ := mem
  have sa := v.left.frontier_subset hx
  have sub : R i ⊆ closure U := (subset_iUnion R i).trans span
  have cs := isPreconnected_iff_subset_of_disjoint_closed.mp (con i) _ _ u.left u.right
    (by rw [u.parts]; exact sub) (by rw [disjoint_iff_inter_eq_empty.mp u.sep, inter_empty])
  have side := cs.resolve_left (fun e => disjoint_left.mp u.sep (e ri) (Or.inr sa))
  apply (Finset.ssubset_iff_of_subset smaller).mpr
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, ri, sa.1⟩, ?_⟩
  intro hi
  obtain ⟨y, ry, cy⟩ := (Finset.mem_filter.mp hi).2
  exact disjoint_left.mp u.sep cy (side ry)

theorem piece [ConnectedSpace X] {p : X} (m : U ∈ 𝓝 p) {n : ℕ} (R : Fin n → Set X)
    (con : ∀ i, IsPreconnected (R i)) (cov : frontier U ⊆ ⋃ i, R i)
    (span : ⋃ i, R i ⊆ closure U) :
    ∃ A ∈ 𝓝 p, IsPreconnected A ∧ A ⊆ closure U := by
  let good (k : ℕ) := ∃ A B, Cut U A B ∧ p ∈ A ∧ (hit R A).card = k
  have ex : ∃ k, good k :=
    ⟨_, closure U, ∅, ⟨isClosed_closure, isClosed_empty, disjoint_empty _, union_empty _⟩,
      subset_closure (mem_of_mem_nhds m), rfl⟩
  obtain ⟨A, B, h, hp, eq⟩ := Nat.find_spec ex
  refine ⟨A, h.nhds hp m, ?_, by rw [← h.parts]; exact subset_union_left⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro C D cl dl cover dis
  by_contra! fail
  obtain ⟨x, hx, nx⟩ := not_subset.mp fail.1
  obtain ⟨y, hy, ny⟩ := not_subset.mp fail.2
  have c : (A ∩ C).Nonempty := ⟨y, hy, (cover hy).resolve_right ny⟩
  have d : (A ∩ D).Nonempty := ⟨x, hx, (cover hx).resolve_left nx⟩
  rcases cover hp with a | b
  · have minimal := Nat.find_min' ex (m := (hit R (A ∩ C)).card)
      ⟨_, _, h.split cl dl cover dis, ⟨hp, a⟩, rfl⟩
    exact (Finset.card_lt_card (strict_hit R con cov span h cl dl cover dis c d)).not_ge
      (eq.le.trans minimal)
  · have rev : A ⊆ D ∪ C := by rwa [union_comm]
    have rd : A ∩ (D ∩ C) = ∅ := by rwa [inter_comm D C]
    have minimal := Nat.find_min' ex (m := (hit R (A ∩ D)).card)
      ⟨_, _, h.split dl cl rev rd, ⟨hp, b⟩, rfl⟩
    exact (Finset.card_lt_card (strict_hit R con cov span h dl cl rev rd d c)).not_ge
      (eq.le.trans minimal)

/-- Finite-component frontiers force local connectedness in a connected space. See `thm:local`. -/
theorem finite_rims {X : Type} [TopologicalSpace X] [T3Space X] [ConnectedSpace X]
    (h : ∀ p : X, ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ ∃ n, Few (frontier U) n) :
    LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro p O ho
  obtain ⟨K, m, cl, sub⟩ := exists_mem_nhds_isClosed_subset ho
  obtain ⟨U, u, s, _, bd⟩ := h p K m
  obtain ⟨R, con, cov⟩ := (components _ _).mp bd
  obtain ⟨A, a, c, e⟩ := piece u R con cov.subset (cov ▸ frontier_subset_closure)
  exact ⟨A, a, c, e.trans ((closure_minimal s cl).trans sub)⟩

end BranchOrder
