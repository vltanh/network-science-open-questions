module

public import StrictExchange.Tip

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X : Type} [Fintype X] {G : SimpleGraph X} {x : X → Bool} {u v : X}

theorem one_flip (G : SimpleGraph X) (x : X → Bool) (u : X) :
    cost G (flipAt x u) - cost G x =
      2 * (boundary G (flipAt x u) u - boundary G x u) := by
  let D (v w : X) := edgeCut G (flipAt x u) v w - edgeCut G x v w
  have parts (v w : X) :
      D v w = bit (v = u) * D u w + bit (w = u) * D u v := by
    by_cases h : v = u
    · subst v
      by_cases e : w = u
      · simp [D, edgeCut, e]
      · simp [e]
    by_cases e : w = u
    · subst w
      simp [h, D]
      rw [edge_sym _ _ v u, edge_sym _ x v u]
    · simp [D, edgeCut, flipAt, h, e]
  have eq : cost G (flipAt x u) - cost G x = ∑ v, ∑ w, D v w := by
    simp only [cost, ← sum_sub_distrib]
    rfl
  rw [eq, boundary, boundary, ← sum_sub_distrib, two_mul]
  have expand : (∑ v, ∑ w, D v w) = ∑ v, ∑ w, (bit (v = u) * D u w + bit (w = u) * D u v) :=
    sum_congr rfl fun v _ => sum_congr rfl fun w _ => parts v w
  rw [expand]
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, bit_one, one_mul]
  rfl

omit [Fintype X] in
theorem both_flips (d : x u ≠ x v) :
    x ∘ Equiv.swap u v = flipAt (flipAt x u) v := by
  have ne : u ≠ v := fun h => d (congrArg x h)
  have a : x v = !(x u) := by revert d; cases x u <;> cases x v <;> simp
  funext w
  by_cases h : w = u
  · simp [h, flipAt, ne, a]
  by_cases t : w = v
  · simp [t, flipAt, ne.symm, a]
  simp [Equiv.swap_apply_of_ne_of_ne h t, flipAt, h, t]

/-- In a cubic bisection with at least two cut edges forming a
    matching, a nonadjacent exchange costs exactly two undirected
    edges for some pair of opposite labels. See `lem:swap`. -/
theorem matched_swap (G : SimpleGraph X)
    (deg : ∀ u, #(univ.filter (G.Adj u)) = 3) (x : X → Bool)
    (matchCut : CutMatching G x) (cut : 4 ≤ cost G x) :
    ∃ u v, x u ≠ x v ∧ ¬G.Adj u v ∧ cost G (x ∘ Equiv.swap u v) = cost G x + 4 := by
  obtain ⟨u,v,d,a,c,b⟩ := tip_pair matchCut cut
  refine ⟨u,v,d,a,?_⟩
  have ne : v ≠ u := fun h => d.symm (congrArg x h)
  have cv := same_boundary x ne (fun h => a h.symm)
  rw [both_flips d]
  have first := one_flip G x u
  have second := one_flip G (flipAt x u) v
  rw [changed_boundary G deg, c] at first
  rw [changed_boundary G deg, cv, b] at second
  omega

end StrictExchange
end
