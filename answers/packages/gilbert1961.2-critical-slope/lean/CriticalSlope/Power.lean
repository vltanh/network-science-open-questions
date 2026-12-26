module

public import CriticalSlope.Rate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

open Real

namespace CriticalSlope

open Filter Topology MeasureTheory

/-- Eliminate the common length from a response estimate and a lower
bound on the connection probability. -/
theorem eliminate {a n t y : ℝ} (ha : 0 < a) (hn : 0 < n) (ht : 0 < t)
    (cost : t ≤ y * n^(-a)) (scale : 1 ≤ y * √n) :
    t^(1 / (1+2*a)) ≤ y := by
  have sm : n^(-(1/2:ℝ)) ≤ y := by
    rw [Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow, ← one_div]
    exact (div_le_iff₀ (by positivity)).mpr scale
  have hy : 0 < y := lt_of_lt_of_le (by positivity) sm
  have mc : n^(-a) ≤ y^(2*a) := by
    have z := Real.rpow_le_rpow (by positivity) sm (show 0 ≤ 2*a by positivity)
    rwa [← Real.rpow_mul hn.le, show -(1/2:ℝ) * (2*a) = -a by ring] at z
  have j : t ≤ y^(1+2*a) := by
    rw [Real.rpow_add hy, Real.rpow_one]
    exact cost.trans (mul_le_mul_of_nonneg_left mc hy.le)
  rw [one_div]
  simpa only [Real.rpow_rpow_inv hy.le (show 1+2*a ≠ 0 by positivity)] using
    Real.rpow_le_rpow ht.le j (show 0 ≤ (1+2*a)⁻¹ by positivity)

/-- The excess divided into the order parameter diverges from the right. -/
theorem vertical {a C : ℝ} {θ : ℝ → ℝ} (ha : 0 < a) (hc : 0 < C)
    (bound : ∀ᶠ h in 𝓝[>] (0:ℝ), h^(1/(1+2*a)) ≤ C * θ h) :
    Tendsto (fun h => θ h / h) (𝓝[>] 0) atTop := by
  have b : 1/(1+2*a)-1 < 0 := sub_neg.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_neg_nhdsGT_zero b).atTop_div_const hc)
  filter_upwards [bound, eventually_mem_nhdsWithin] with h c hh
  have hh' : 0 < h := hh
  rw [Real.rpow_sub_one hh'.ne', div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hc).mpr (by rwa [mul_comm (θ h) C])) hh'.le

variable {I A : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace A]
    {n T : ℕ} [NeZero n] {a K u v : ℝ} {whole : ℕ → ℝ}

/-- Power bound for a window whose crossing can be decided by plans
satisfying the arm estimates. -/
theorem strict_window {l h M : ℝ} (hl : 0 < l) (hh : l < h)
    (ha : 0 < a) (ha' : a < 1/2) (hk : 0 ≤ K) (hu : 0 ≤ u) (hv : 0 < v)
    (hw : ∀ k, whole k ∈ Set.Icc (0:ℝ) 1)
    (jump : law whole (Fintype.card I * h) - law whole (Fintype.card I * l) ≤ 1)
    (data : ∀ x ∈ Set.Ioo l h, Nonempty (Observation I A n T x a K u v whole))
    (uniform : 4*K^3/(1/2-a) * (h * exp h) ≤ v*M)
    (scale : 1 ≤ M * u * √(n:ℝ)) :
    (h-l)^(1/(1+2*a)) ≤ M*u := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply eliminate ha hn (sub_pos.mpr hh) _ scale
  apply le_of_mul_le_mul_left _ hv
  calc
    _ ≤ _ := window hl hh ha ha' hk hu hw jump data
    _ ≤ v*M * (u * (n:ℝ)^(-a)) := mul_le_mul_of_nonneg_right uniform (by positivity)
    _ = _ := by ring

end CriticalSlope
