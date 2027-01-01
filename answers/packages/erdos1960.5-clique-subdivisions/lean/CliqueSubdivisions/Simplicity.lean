module

public import CliqueSubdivisions.SimplicityProfile
public import CliqueSubdivisions.Marginal

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

theorem simplicity_bound (n : ℕ) (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hc : ∀ S T, S.card = T.card → w S = w T) :
    variation (graphMass w) (coefficientMixture w) ≤
      ∑ S, w S * simplicityCost (coreSize S) (coreSurplus S) := by
  exact Simplicity.aggregate hw hc

theorem simplicity_of_tightness (w : ∀ n, EdgeSet n → ℝ) (ζ : ℕ → ℝ)
    (hw : ∀ n S, 0 ≤ w n S) (hw₁ : ∀ n, ∑ S, w n S = 1)
    (hc : ∀ n S T, S.card = T.card → w n S = w n T)
    (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hzeta : Tendsto ζ atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (htight : TightProfiles w ζ) : SimplicityComparison w := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (Histogram.variation_nonneg _ _)
  intro ε hε
  obtain ⟨C,_,hC⟩ := htight (ε/2) (half_pos hε)
  have hη := (Real.tendsto_sqrt_atTop.comp hlarge).const_div_atTop C
  have hsmall := hzeta.const_mul 32768
  rw [mul_zero] at hsmall
  filter_upwards [hζ, hzeta.eventually_lt_const (show (0:ℝ) < 1/32 by norm_num),
    hlarge.eventually (eventually_ge_atTop 256),
    hη.eventually_lt_const (show (0:ℝ) < 1/8 by norm_num),
    hsmall.eventually_lt_const (half_pos hε), hC] with n hz hz' hl he hs hbad
  simp only [Function.comp_apply] at he
  exact ((simplicity_bound n (w n) (hw n) (hc n)).trans
    (Simplicity.near_bound (w n) (hw n) (hw₁ n) hz hz'.le hl he.le)).trans_lt
      (by linarith only [hs, hbad])

theorem positive_simplicity (D : ℕ) (hp : PositiveProfiles D) : PositiveSimplicity D := by
  intro t ht
  obtain ⟨ζ,hζ,hzeta,hlarge,_,htight⟩ := hp t ht
  refine simplicity_of_tightness _ ζ (fun n => edge_nonneg n D t)
    (fun n => independent_sum _ _) ?_ hζ hzeta hlarge htight
  intro n S T he
  simp only [independent,he]

theorem fixed_threshold (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (hr : PositiveRouting D) (m : ℕ → ℕ) :
    let scale := fun n => rescaled n D (m n)
    let q := fun n => prob uniformOrder (fun π : Ordering n =>
      occurs (⊤ : SimpleGraph (Fin (D+1))) (reveal π (m n)))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  exact fixed_marginal D hD hp (positive_simplicity D hp) hr m

theorem independent_threshold (D : ℕ) (hD : 4 ≤ D) (hp : PositiveProfiles D)
    (hr : PositiveRouting D)
    (p : ℕ → ℝ) (hprob : ∀ n, p n ∈ Set.Icc (0:ℝ) 1) :
    let scale := fun n : ℕ => ((n:ℝ)*p n-1) * (n:ℝ)^(1/(D:ℝ))
    let q := fun n => prob (independent (p n)) (occurs (n := n) (⊤ : SimpleGraph (Fin (D+1))))
    (∀ t : ℝ, Tendsto scale atTop (𝓝 t) → Tendsto q atTop (𝓝 (tail (intensity D t) (D+1)))) ∧
    (Tendsto scale atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto scale atTop atTop → Tendsto q atTop (𝓝 1)) := by
  exact independent_marginal D hD hp (positive_simplicity D hp) hr p hprob

end

end CliqueSubdivisions
