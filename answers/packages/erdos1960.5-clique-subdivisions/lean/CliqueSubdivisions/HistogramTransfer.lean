module

public import CliqueSubdivisions.HistogramFit

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

namespace Histogram

variable {s n R u : ℕ} {α β z ζ δ : ℝ}

private lemma relative_half {a b : ℝ} (hb : 0 ≤ b) (hδ : δ ≤ 1/4) (h : |a-b| ≤ δ*b) :
    b/2 ≤ a := by
  linarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_right hδ hb, hb]

private lemma ratio_error {A B : ℝ} (hA : 0 < A) (hζ : 0 < ζ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (hB : B = A*ζ/3)
    (ha : |α-A| ≤ δ*A) (hb : |β-B| ≤ δ*B) :
    |3*β/α-ζ| ≤ 4*δ*ζ := by
  have hhalf := relative_half hA.le hδ' ha
  have hα : 0 < α := by linarith only [hhalf, hA]
  rw [div_sub' hα.ne', abs_div, abs_of_pos hα, div_le_iff₀ hα]
  have hj : |3*β-3*B| ≤ 3*(δ*B) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  have hi : |3*B-α*ζ| ≤ δ*A*ζ := by
    rw [show 3*B-α*ζ = (A-α)*ζ by rw [hB]; ring, abs_mul, abs_of_pos hζ, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right ha hζ.le
  refine (abs_sub_le _ (3*B) _).trans ?_
  refine (add_le_add hj hi).trans ?_
  rw [hB]
  linarith only [mul_le_mul_of_nonneg_right hhalf (show 0 ≤ δ*ζ by positivity)]

private lemma inverse_bound (hn : 0 < n) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32)
    (hα : 0 < α) (hz : 0 < z) (hb : n * poissonAtom ζ 3 / 2 ≤ α*z/3) :
    4/(α*z) ≤ 32/(n*ζ^3) := by
  have he : 1/2 ≤ Real.exp (-ζ) := by linarith only [Real.add_one_le_exp (-ζ), hζ']
  have hc := mul_le_mul_of_nonneg_right he (show 0 ≤ n * ζ^3 by positivity)
  norm_num [poissonAtom] at hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hc,hb]

private lemma cost_simplify (hn : 0 < n) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32)
    (hz : z ≤ 2*ζ) (hi : 4/(α*z) ≤ 32/(n*ζ^3)) (δ : ℝ) :
    ((64*n*ζ^4*(4*δ))^2 + 1) * (4/(α*z)) + 32*z ≤
      32/(n*ζ^3) + 64*ζ + 32*256^2*(n*ζ^4*δ^2) := by
  let L := 32 * 256^2 * (n * ζ^4 * δ^2)
  have hl : 0 ≤ L := by unfold L; positivity
  calc
    _ ≤ ((64*n*ζ^4*(4*δ))^2 + 1) * (32/(n*ζ^3)) + 64*ζ :=
      add_le_add (mul_le_mul_of_nonneg_left hi (by positivity)) (by linarith only [hz])
    _ = 32/(n*ζ^3) + 64*ζ + L*ζ := by
      unfold L
      field_simp
      ring
    _ ≤ _ := add_le_add_right (mul_le_of_le_one_right hl (by linarith only [hζ'])) _

/-- Center the low coordinates at the values left by the reference high means. -/
lemma profile_transfer (hn : 0 < n) (hu : u ≤ s) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (hfit : histogramProfile s R u n ζ δ) :
    variation (conditionedMass s R u) (poissonVector (exactRates R n ζ)) ≤
      32 / (n * ζ^3) + 64 * ζ + 32 * 256^2 * (n * ζ^4 * δ^2) +
        Real.sqrt (8192 * (n * ζ^4 * δ^2)) := by
  let A := n * poissonAtom ζ 2
  let B := n * poissonAtom ζ 3
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr hn) (atom_pos hζ _)
  have hB : 0 < B := mul_pos (Nat.cast_pos.mpr hn) (atom_pos hζ _)
  have hBA : B = A*ζ/3 := by norm_num [A, B, poissonAtom]; ring
  let a := (s:ℝ)-u + (∑ i, ((i.val:ℝ)+1) * exactRates R n ζ i)
  let b := (u:ℝ) - (∑ i, ((i.val:ℝ)+2) * exactRates R n ζ i)
  obtain ⟨ha, hb⟩ : |a-A| ≤ δ*A ∧ |b-B| ≤ δ*B := hfit
  have ha₀ : 0 < a := (half_pos hA).trans_le (relative_half hA.le hδ' ha)
  have hb₀ : 0 < b := (half_pos hB).trans_le (relative_half hB.le hδ' hb)
  let w := 3*b/a
  have hw : 0 < w := by unfold w; positivity
  have hb' : b = a*w/3 := by unfold w; field_simp
  have hw' : |w-ζ| ≤ 4*δ*ζ := ratio_error hA hζ hδ hδ' hBA ha hb
  have hδ₀ : 0 ≤ 4*δ := by positivity
  have hδ₁ : 4*δ ≤ 1 := by linarith only [hδ']
  have hwt : w ≤ 2*ζ := by
    linarith only [(abs_le.mp hw').2, mul_le_mul_of_nonneg_right hδ₁ hζ.le]
  have hw₁ : w ≤ 1/16 := by linarith only [hwt,hζ']
  have hb₁ : B/2 ≤ a*w/3 := (relative_half hB.le hδ' hb).trans_eq hb'
  have hi := inverse_bound hn hζ hζ' ha₀ hw hb₁
  have ha' : |a-A| ≤ (4*δ)*A :=
    ha.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ]) hA.le)
  have hcost := tilt_cost_bound (s := s) (R := R) (u := u) ha₀ hw hw₁ hζ hζ' hδ₀ hδ₁ ha' hw'
    (show (s:ℝ)-u + _ = a from rfl) hb'
  have hc := (conditioned_histogram s R u a w hu ha₀ hw).2
  have hshift := rate_comparison n R a w ζ (4*δ) ha₀ hw hζ hζ' hδ₀ hδ₁ ha' hw'
  have hrate := (poisson_affinity R _ _ (tilt_nonneg R ha₀ hw) (exact_nonneg n R hζ)).2
  refine (variation_triangle (conditioned_sum R hu).summable
    (vector_sum (tiltRates R a w)).summable (vector_sum _).summable).trans ?_
  refine add_le_add (hc.trans (hcost.trans (cost_simplify hn hζ hζ' hwt hi δ))) ?_
  exact hrate.trans (Real.sqrt_le_sqrt (hshift.trans_eq (by ring)))

end Histogram

theorem histogram_profile (n s R u : ℕ) (ζ δ : ℝ) (hn : 0 < n) (hu : u ≤ s)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4)
    (hfit : histogramProfile s R u n ζ δ) :
    variation (conditionedMass s R u) (poissonVector (exactRates R n ζ)) ≤
      32 / (n * ζ^3) + 64 * ζ + 32 * 256^2 * (n * ζ^4 * δ^2) +
        Real.sqrt (8192 * (n * ζ^4 * δ^2)) := by
  exact Histogram.profile_transfer hn hu hζ hζ' hδ hδ' hfit

theorem histogram_limit (s R u : ℕ → ℕ) (ζ δ : ℕ → ℝ)
    (hprof : ∀ᶠ n in atTop, u n ≤ s n ∧ 0 < ζ n ∧ 0 ≤ δ n ∧ δ n ≤ 1/4 ∧
      histogramProfile (s n) (R n) (u n) n (ζ n) (δ n))
    (hzeta : Tendsto ζ atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 4 * δ n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => variation (conditionedMass (s n) (R n) (u n))
      (poissonVector (exactRates (R n) n (ζ n)))) atTop (𝓝 0) := by
  have h := (((hlarge.const_div_atTop 32).add (hzeta.const_mul 64)).add
    (hsmall.const_mul (32*256^2))).add (hsmall.const_mul 8192).sqrt
  simp only [mul_zero, Real.sqrt_zero, add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => Histogram.variation_nonneg _ _
  filter_upwards [hprof, eventually_gt_atTop 0,
    hzeta.eventually_lt_const (show (0:ℝ)<1/32 by norm_num)] with n hfit hn hζ'
  obtain ⟨hu,hζ,hδ,hδ',hprofile⟩ := hfit
  exact histogram_profile n _ _ _ _ _ hn hu hζ hζ'.le hδ hδ' hprofile

end

end CliqueSubdivisions
