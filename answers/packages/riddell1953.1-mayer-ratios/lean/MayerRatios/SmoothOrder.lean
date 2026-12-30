module

public import MayerRatios.FlowBond

@[expose] public section

namespace MayerRatios.Jacobi

open Filter Topology Finset MeasureTheory Variation
open scoped Classical
noncomputable section

/-- The signed rooted graph moments equal the unnormalized tree coefficients. -/
lemma moment_eq_raw {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f) : moment f = raw f := by
  funext n
  rw [moment, graphMayer_eq_mayer hf, mayer, mul_assoc, mul_div_cancel₀ _ (by positivity),
    ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, raw]

/-- A bound for a fixed moment in terms of the mass lost by decreasing the interaction. -/
lemma ordered_moment_bound {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hl : g ≤ f) (n : ℕ) :
    0 ≤ moment f (n+1) - moment g (n+1) ∧
      moment f (n+1) - moment g (n+1) ≤
        (mass f - mass g) * (n+2:ℝ) / 2 * convolution (moment f) (moment f) n := by
  rw [moment_eq_raw hf, moment_eq_raw hg]
  have he (x) : f x - g x ≤ 1 := (sub_le_self _ (hg.nonneg x)).trans (hf.le_one x)
  obtain ⟨hc,hvar⟩ := bondVariation hd hg hf hl he n
  have hdiff : DifferentiableOn ℝ (fun t => raw (blend g f t) (n+1)) (Set.Ioo 0 1) := by
    intro t ht
    obtain ⟨_,ha,_⟩ := hvar t ht
    exact ha.differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,hs⟩ := exists_deriv_eq_slope _ zero_lt_one hc hdiff
  obtain ⟨a,ha,hp,hu,_⟩ := hvar t ht
  rw [ha.deriv, blend_one, blend_zero, sub_zero, div_one] at hs
  rw [← hs]
  have hrep := blend_repulsive hg hf hl (Set.Ioo_subset_Icc_self ht)
  have hle : blend g f t ≤ f := by
    intro x
    unfold blend
    have h := mul_le_mul_of_nonneg_right ht.2.le (sub_nonneg.mpr (hl x))
    linarith
  have hmono := (orderedBonds hd hrep hf hle).1
  have hm := mass_inc hg hf hl
  refine ⟨hp,hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  unfold convolution
  exact sum_le_sum fun i _ => mul_le_mul (hmono _) (hmono _)
    (raw_pos hd hrep _).le (raw_pos hd hf _).le

/-- Ordered perturbations with converging mass preserve every fixed moment. -/
theorem ordered_moment_limit {d : ℕ} (hd : 0 < d) {f : Space d → ℝ}
    (hf : Repulsive f) {g : ℕ → Space d → ℝ}
    (hg : ∀ j, Repulsive (g j)) (hl : ∀ j, g j ≤ f)
    (hm : Tendsto (fun j => mass (g j)) atTop (𝓝 (mass f))) (n : ℕ) :
    Tendsto (fun j => moment (g j) n) atTop (𝓝 (moment f n)) := by
  cases n with
  | zero =>
    have hz (j : ℕ) : moment (g j) 0 = 1 := by rw [moment_eq_raw (hg j), raw_zero (hg j)]
    simp only [hz, moment_eq_raw hf, raw_zero hf]
    exact tendsto_const_nhds
  | succ n =>
    have hb (j : ℕ) := ordered_moment_bound hd hf (hg j) (hl j) n
    have hu := (((hm.const_sub (mass f)).mul_const (n+2:ℝ)).div_const 2).mul_const
      (convolution (moment f) (moment f) n)
    rw [sub_self, zero_mul, zero_div, zero_mul] at hu
    have ht : Tendsto (fun j => moment f (n+1) - moment (g j) (n+1)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
        (fun j => (hb j).1) (fun j => (hb j).2)
    simpa only [sub_sub_cancel,sub_zero] using ht.const_sub (moment f (n+1))

end
end MayerRatios.Jacobi
