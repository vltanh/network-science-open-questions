module

public import MayerRatios.PivotDerivSymmetry

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Flux

private lemma normalization (n : ℕ) (z : ℝ) :
    ((n+2).choose 2 : ℝ) * z / (n+1).factorial = (n+2:ℝ) / (2 * n.factorial) * z := by
  have h := Nat.add_choose_mul_factorial_mul_factorial n 2
  rw [Nat.factorial_two,Nat.factorial_succ (n+1)] at h
  have he : ((n+2).choose 2 : ℝ) * n.factorial * 2 =
      (n+2:ℝ) * (n+1).factorial := by exact_mod_cast h
  rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
  linear_combination z * he

private lemma pairs_card (ι : Type) [Fintype ι] :
    (pairs ι).card = (Fintype.card (Option ι)).choose 2 :=
  SimpleGraph.card_edgeFinset_top_eq_card_choose_two

lemma sum_pairs {d : ℕ} {f h : Space d → ℝ} (hf : ∀ y, f (-y) = f y)
    (hh : ∀ y, h (-y) = h y) (n : ℕ) :
    (∑ e ∈ pairs (Option (Fin n)), ∫ x, pivot f h e x) / (n+1).factorial =
      (n+2:ℝ) / (2 * n.factorial) * ∫ x, pivot f h (edge (Fin n)) x := by
  have he := all_equal hf hh (some (none : Option (Fin n))) (by simp)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,pairs_card,Fintype.card_option,
    Fintype.card_option,Fintype.card_fin]
  exact normalization n _

end Flux

theorem derivative_integral {d : ℕ} {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g) (n : ℕ) :
    ContinuousOn (fun t => raw (blend f g t) (n+1)) (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (fun s => raw (blend f g s) (n+1))
        ((n+2:ℝ) / (2 * n.factorial) * ∫ x, pivot (blend f g t) (g-f) (edge (Fin n)) x) t := by
  have eq (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      raw (blend f g t) (n+1) =
        Flux.signed (Option (Fin n)) (blend f g t) / (n+1).factorial := by
    rw [Flux.signed_eq _ (blend_repulsive hf hg hfg ht),Fintype.card_option,Fintype.card_fin,
      mul_div_cancel_left₀ _ (by positivity)]
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :=
    (Flux.derivative (Option (Fin n)) hf hg hfg ht).div_const ((n+1).factorial:ℝ)
  constructor
  · exact ContinuousOn.congr (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => eq t ht)
  intro t ht
  have hc := Set.Ioo_subset_Icc_self ht
  refine ((hd t hc).congr_deriv (Flux.sum_pairs (blend_repulsive hf hg hfg hc).even
    (fun y => ?_) n)).congr_of_eventuallyEq ?_
  · rw [Pi.sub_apply,Pi.sub_apply,hg.even,hf.even]
  · exact eventually_of_mem (Icc_mem_nhds ht.1 ht.2) eq

end
end MayerRatios.Variation
