module

public import Tetrix.Ports

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Tetrix


theorem finite_cells (k : ℕ) : (range (cell k)).Finite := by
  let a := fun (f : Fin k → Letter) j => if h : j < k then f ⟨j,h⟩ else (0 : Letter)
  refine (finite_range fun f => cell k (a f)).subset ?_
  rintro x ⟨u, rfl⟩
  exact ⟨initialWord k u, congr_cell (fun j m => by simp [a, initialWord, m])⟩

theorem crossing {B : Set Point} (c : IsPreconnected B) (s : B ⊆ tetrahedron)
    (k : ℕ) (u : Address) (m : (B ∩ cell k u).Nonempty) (out : ¬ B ⊆ cell k u) :
    ∃ x ∈ B ∩ cell k u, ∃ v, x ∈ cell k v ∧ cell k u ≠ cell k v := by
  let F := range (cell k) \ {cell k u}
  have cl : IsClosed (⋃₀ F) := ((finite_cells k).subset sdiff_subset).isClosed_sUnion
    (by rintro _ ⟨⟨v,rfl⟩,_⟩; exact cell_closed _ _)
  have cover : B ⊆ cell k u ∪ ⋃₀ F := by
    intro z b
    obtain ⟨v, t⟩ := mem_iUnion.mp (show z ∈ stage k from mem_iInter.mp (s b) k)
    by_cases eq : cell k v = cell k u
    · exact Or.inl (eq ▸ t)
    · exact Or.inr (mem_sUnion.mpr ⟨cell k v, ⟨mem_range_self _, eq⟩, t⟩)
  obtain ⟨z, zb, no⟩ := not_subset.mp out
  have b : (B ∩ ⋃₀ F).Nonempty := ⟨z, zb, (cover zb).resolve_left no⟩
  obtain ⟨x, xb, xu, t⟩ := isPreconnected_closed_iff.mp c _ _ (cell_closed _ _) cl cover m b
  obtain ⟨_, ⟨⟨v,rfl⟩, ne⟩, xw⟩ := mem_sUnion.mp t
  exact ⟨x, ⟨xb, xu⟩, v, xw, Ne.symm ne⟩

theorem move_inside {B : Set Point} (c : IsPreconnected B) (s : B ⊆ tetrahedron)
    (k : ℕ) (u : Address) (m : (B ∩ cell k u).Nonempty) (d : Disjoint B (marks k u)) :
    ∃ w, B ⊆ cell (k+1) w := by
  obtain ⟨z, zb, zu⟩ := m
  obtain ⟨w, t⟩ := mem_iUnion.mp (show z ∈ stage (k+1) from mem_iInter.mp (s zb) _)
  have parent := unmarked zu (shrink _ _ t) (disjoint_left.mp d zb)
  have eq := equal_offsets parent
  refine ⟨w, ?_⟩
  by_contra no
  obtain ⟨x, ⟨xb, xw⟩, v, xv, ne⟩ := crossing c s (k+1) w ⟨z, zb, t⟩ no
  obtain ⟨i, e⟩ := overlap xw xv ne
  exact disjoint_left.mp d xb (by
    have a : x = joint k u (w k) i := by
      funext j
      rw [e j, append, joint, eq]
    rw [a]
    exact marked _ _ _ _)

theorem spare {n : ℕ} {R : Fin n → Set Point}
    (d : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (hn : 10 < n) (k : ℕ) (u : Address) :
    ∃ i, Disjoint (R i) (marks k u) := by
  by_contra! no
  have ex : ∀ i, ∃ p : Pair, joint k u p.val.1 p.val.2 ∈ R i := by
    intro i
    obtain ⟨_, h, p, rfl⟩ := not_disjoint_iff.mp (no i)
    exact ⟨p, h⟩
  choose p hp using ex
  have inj : Injective p := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (d i j ne) (hp i) (eq.symm ▸ hp j)
  exact hn.not_ge (by simpa [card_pair] using Fintype.card_le_of_injective p inj)

end Tetrix
