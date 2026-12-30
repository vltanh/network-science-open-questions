module

public import DiameterThree.RobustCover
public import DiameterThree.LocalTrace

@[expose] public section

namespace DiameterThree.Robust

open Finset Matrix DiameterThree.Compress
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]
variable {G H : SimpleGraph V} {A : Kernel V} {d : ℝ}

lemma remote_row (h : Model G A d) (hr : Three (G ⊔ H))
    {i : V} (hi : i ∈ remote G H) :
    surplus (ball A d) i + ((Fintype.card V:ℝ) - volume d) ≤
      (A *ᵥ A *ᵥ edge H *ᵥ 1) i := by
  have ent (j : V) : max (ball A d i j - 1) 0 + 1 ≤
      ball A d i j + (A * (A * edge H)) i j := by
    have hp := h.pos.mul (h.pos.mul (edge_good H)) i j
    rw [← le_sub_iff_add_le, max_le_iff]
    refine ⟨by linarith, ?_⟩
    rcases remote_path h hr hi j with cover | ⟨cover,_⟩
    · linarith
    · linarith [(h.cover i j).1]
  have hb : ∑ j, ball A d i j = volume d := by
    simpa [mulVec, dotProduct] using congrFun h.toFlat.row_ball i
  have sum := sum_le_sum (s := univ) fun j _ => ent j
  rw [sum_add_distrib, sum_add_distrib, hb, sum_const, card_univ, nsmul_eq_mul, mul_one] at sum
  rw [mulVec_mulVec _ A (edge H), mulVec_mulVec]
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, surplus]
  linarith only [sum]

/-- Each missing destination in a remote row consumes a walk ending in H. -/
lemma remote_budget (h : Model G A d) (hr : Three (G ⊔ H)) :
    (∑ i ∈ remote G H, surplus (ball A d) i) +
      (#(remote G H):ℝ) * ((Fintype.card V:ℝ) - volume d) ≤
      2 * (#H.edgeFinset:ℝ) * d^2 := by
  have hp := h.pos.pos (h.pos.pos ((edge_good H).pos (x := 1) (by intro i; simp)))
  have b := (sum_le_sum fun i hi => remote_row h hr (i := i) hi).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp i))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at b
  refine b.trans (le_of_eq ?_)
  change total (A *ᵥ A *ᵥ edge H *ᵥ 1) = _
  rw [h.toFlat.total, h.toFlat.total, edge_total]
  ring

lemma surplus_budget (h : Model G A d) (hr : Three (G ⊔ H)) :
    let t := (Fintype.card V:ℝ) - volume d
    (∑ i ∈ remote G H, surplus (ball A d) i) + (Fintype.card V:ℝ) * t ≤
      2 * (#H.edgeFinset:ℝ) * (d^2 + (d+1)*max t 0) := by
  intro t
  have b := (mul_le_mul_of_nonneg_left (le_max_left t 0)
    (Nat.cast_nonneg (α := ℝ) #(remote G H)ᶜ)).trans
      (mul_le_mul_of_nonneg_right (excluded h H) (le_max_right _ _))
  have a : (#(remote G H):ℝ) + (#(remote G H)ᶜ:ℝ) = (Fintype.card V:ℝ) := by
    exact_mod_cast card_add_card_compl (remote G H)
  have p := remote_budget h hr
  linarith only [p,b,congrArg (fun z:ℝ => z*t) a]

end
end DiameterThree.Robust
