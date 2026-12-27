module

public import Tetrix.Refinement

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Tetrix


theorem avoid {n : ℕ} {R : Fin n → Set Point}
    (t : ∀ i, IsCompact (R i) ∧ IsConnected (R i) ∧ R i ⊆ tetrahedron)
    (d : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (hn : 10 < n) :
    ∃ δ > 0, ∀ k, radius k < δ → ∀ u, ∃ i, Disjoint (R i) (cell k u) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have ne : i ≠ j := by simp [i,j]
  obtain ⟨x, h, m⟩ := ((t i).1.prod (t j).1).exists_isMinOn
    ((t i).2.1.1.prod (t j).2.1.1) continuous_dist.continuousOn
  have z : x.1 ≠ x.2 := fun e => disjoint_left.mp (d i j ne) h.1 (e.symm ▸ h.2)
  refine ⟨_, dist_pos.mpr z, fun k lt u => ?_⟩
  by_contra! no
  obtain ⟨a, ai, au⟩ := not_disjoint_iff.mp (no i)
  obtain ⟨b, bj, bu⟩ := not_disjoint_iff.mp (no j)
  have v : dist x.1 x.2 ≤ dist a b := m (show (a,b) ∈ R i ×ˢ R j from ⟨ai,bj⟩)
  exact lt.not_ge (v.trans (locate k u au bu))

/-- Disjoint connected rows and disjoint connected columns cannot cross at arbitrarily large width. See `thm:grid`. -/
theorem grid {n : ℕ} (R C : Fin n → Set Point)
    (rows : ∀ i, IsCompact (R i) ∧ IsConnected (R i) ∧ R i ⊆ tetrahedron)
    (cols : ∀ i, IsCompact (C i) ∧ IsConnected (C i) ∧ C i ⊆ tetrahedron)
    (rd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (cd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hit : ∀ i j, (R i ∩ C j).Nonempty) : n ≤ 10 := by
  by_contra! nbig
  have all : ∀ k, ∃ u, ∀ i j, ((R i ∪ C j) ∩ cell k u).Nonempty := by
    intro k
    induction k with
    | zero =>
      let u : Address := fun _ => 0
      refine ⟨u, fun i j => ?_⟩
      obtain ⟨x, m⟩ := (rows i).2.1.1
      obtain ⟨v, e⟩ := mem_iUnion.mp (show x ∈ stage 0 from mem_iInter.mp ((rows i).2.2 m) 0)
      exact ⟨x, Or.inl m, by rwa [congr_cell (v := v) (fun _ h => (Nat.not_lt_zero _ h).elim)]⟩
    | succ k ih =>
      obtain ⟨u, touch⟩ := ih
      obtain ⟨i, a⟩ := spare rd nbig k u
      obtain ⟨j, b⟩ := spare cd nbig k u
      obtain ⟨w, sub⟩ := move_inside ((rows i).2.1.union (hit i j) (cols j).2.1).2
        (union_subset (rows i).2.2 (cols j).2.2) k u (touch i j)
        (disjoint_union_left.mpr ⟨a, b⟩)
      refine ⟨w, fun i' j' => ?_⟩
      obtain ⟨x, p, q⟩ := hit i' j
      exact ⟨x, Or.inl p, sub (Or.inr q)⟩
  obtain ⟨a, pa, ar⟩ := avoid rows rd nbig
  obtain ⟨b, pb, bc⟩ := avoid cols cd nbig
  obtain ⟨k, t⟩ := small (lt_min pa pb)
  obtain ⟨u, meet⟩ := all k
  obtain ⟨i, a⟩ := ar k (t.trans_le (min_le_left _ _)) u
  obtain ⟨j, b⟩ := bc k (t.trans_le (min_le_right _ _)) u
  obtain ⟨x, v, z⟩ := meet i j
  exact disjoint_left.mp (disjoint_union_left.mpr ⟨a,b⟩) v z

end Tetrix
