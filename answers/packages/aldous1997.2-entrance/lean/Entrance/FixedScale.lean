module

public import Entrance.Escape

/-! Compactness from separate probability bounds at one level. -/

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

/-- Separate positive-probability level tests give a common deterministic scale bound. See `lem:level-scale`. -/
theorem levelScale (I : Type) [Fintype I] (y : I → ℝ) (q s p C L : ℝ)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A D : Ω → ℝ → ℝ) (e : Ω → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hs : 0 < s) (hp : 0 < p) (hL : 0 < L) (hS : 0 < size y)
    (hD : ∀ ω u, 0 < u → IsLUB ((fun w => -A ω w) '' Set.Icc 0 u) (D ω u))
    (herr : ∀ ω u, u ∈ Set.Icc (1/2 : ℝ) 2 → |A ω u - drift y q u| ≤ e ω)
    (hi : Integrable (fun ω => e ω ^ 2) μ)
    (he : (∫ ω, e ω ^ 2 ∂μ) ≤ C * size y ∧ C < L^2*p)
    (h2 : p ≤ μ.real {ω | D ω 2 < s})
    (h1 : p ≤ μ.real {ω | s ≤ D ω 1 ∧ D ω (1/2) < s}) :
    |drift y q 1| + size y ≤ 10*s + (22*L)^2 := by
  let R := L * Real.sqrt (size y)
  have hR : 0 < R := mul_pos hL (Real.sqrt_pos.mpr hS)
  have he2 : R^2 = L^2 * size y := by
    rw [show R = L * Real.sqrt (size y) by rfl,mul_pow,Real.sq_sqrt hS.le]
  have pick (A : Set Ω) (hA : p ≤ μ.real A) : ∃ ω ∈ A, e ω ≤ R := by
    by_contra! h
    have sub : A ⊆ {ω | R^2 ≤ e ω ^ 2} :=
      fun ω hω => pow_le_pow_left₀ hR.le (h ω hω).le _
    have ma := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => sq_nonneg (e ω)) hi (R^2)
    have hb := (mul_le_mul_of_nonneg_left
      (hA.trans (measureReal_mono sub (measure_ne_top _ _))) (sq_nonneg R)).trans
      (ma.trans he.1)
    rw [he2] at hb
    have hratio : L^2 ≤ C/p := by
      rw [le_div_iff₀ hp]
      apply le_of_mul_le_mul_right _ hS
      linarith
    exact ((div_lt_iff₀ hp).mpr he.2).not_ge hratio
  obtain ⟨ω,hω,heω⟩ := pick _ h2
  change D ω 2 < s at hω
  have ht : -s - R ≤ drift y q 2 := by
    have hb : -A ω 2 ≤ D ω 2 := (hD ω 2 (by norm_num)).1 ⟨2,⟨by norm_num,le_rfl⟩,rfl⟩
    linarith [(abs_le.mp (herr ω 2 (by constructor <;> norm_num))).2]
  obtain ⟨ω',⟨hg,hh⟩,heω'⟩ := pick _ h1
  have hr : max 0 (D ω' (1/2)) < D ω' 1 := max_lt (hs.trans_le hg) (hh.trans_le hg)
  obtain ⟨_,⟨u,hu,rfl⟩,hl,_⟩ := (hD ω' 1 zero_lt_one).exists_between hr
  have hl' := max_lt_iff.mp hl
  have hhalf : 1/2 ≤ u := by
    by_contra! h
    exact hl'.2.not_ge ((hD ω' _ (by norm_num)).1 ⟨u,⟨hu.1,h.le⟩,rfl⟩)
  have hj : drift y q u ≤ R := by
    have hw := (abs_le.mp (herr ω' u ⟨hhalf,hu.2.trans (by norm_num)⟩)).1
    linarith [hl'.1]
  have hb := driftTest I y q u R s hy hR.le hs.le hhalf hu.2 hj ht
  unfold R at hb
  nlinarith [sq_nonneg (Real.sqrt (size y) - 22*L), Real.sq_sqrt hS.le,
    abs_nonneg (drift y q 1)]

end Entrance
