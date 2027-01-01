module

public import CliqueSubdivisions.HistogramConvergence
public import CliqueSubdivisions.HistogramRare

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

namespace Histogram

private lemma variation_one {X : Type} {p q : X → ℝ} (hp : HasSum p 1) (hq : HasSum q 1)
    (hp₀ : ∀ y, 0 ≤ p y) (hq₀ : ∀ y, 0 ≤ q y) : variation p q ≤ 1 := by
  refine variation_loss hq hp hp₀ 0 hq (fun y => ?_)
  simp [hq₀ y]

private lemma variation_average {I X : Type} [Fintype I] {w : I → ℝ}
    {p : I → X → ℝ} {q : X → ℝ} (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hp : ∀ i, HasSum (p i) 1) (hq : HasSum q 1) :
    variation (fun y => ∑ i, w i * p i y) q ≤ ∑ i, w i * variation (p i) q := by
  have h₀ : HasSum (fun y => ∑ i, w i * p i y) 1 := by
    have h : HasSum (fun y => ∑ i, w i * p i y) (∑ i, w i * 1) :=
      hasSum_sum fun i _ => (hp i).mul_left (w i)
    simpa only [mul_one, hw₁] using h
  have h₁ : HasSum (fun y => ∑ i, w i * |p i y - q y|)
      ((∑ i, w i * variation (p i) q) * 2) := by
    rw [sum_mul]
    apply hasSum_sum
    intro i _
    rw [mul_assoc, variation, div_mul_cancel₀ _ (by norm_num)]
    exact ((hp i).sub hq).summable.abs.hasSum.mul_left _
  rw [variation, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply hasSum_le _ (h₀.sub hq).summable.abs.hasSum h₁
  intro y
  have he : (∑ i, w i * p i y) - q y = ∑ i, w i * (p i y - q y) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw₁, one_mul]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hw i)]

private lemma profile_average {I : Type} [Fintype I] {w : I → ℝ} (s u : I → ℕ)
    {p : I → (ℕ → ℕ) → ℝ} (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hp : ∀ i y, 0 ≤ p i y) (hp₁ : ∀ i, HasSum (p i) 1)
    {n : ℕ} {ζ η : ℝ} (hn : 0 < n) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32)
    (ht : tolerance n η ≤ 1/4) :
    variation (fun y => ∑ i, w i * p i y) (poissonSequence (degreeRates n ζ)) ≤
      (∑ i, w i * variation (p i) (completeMass (s i) (u i) (u i))) +
        comparisonError n ζ η + prob w (fun i => ¬ nearProfile (s i) (u i) n ζ η) := by
  let q := poissonSequence (degreeRates n ζ)
  let a (i : I) := completeMass (s i) (u i) (u i)
  let B (i : I) := ¬ nearProfile (s i) (u i) n ζ η
  have hq : HasSum q 1 := sequence_sum (degree_nonneg n hζ) (degree_summable _ _)
  have h (i : I) : variation (p i) q ≤ variation (p i) (a i) +
      comparisonError n ζ η + if B i then 1 else 0 := by
    by_cases he : nearProfile (s i) (u i) n ζ η
    · rw [ite_eq_right (show ¬ B i from not_not.mpr he), add_zero]
      exact (variation_triangle (hp₁ i).summable (complete_sum (u i) he.1).summable
        hq.summable).trans (add_le_add_right (full_bound hn hζ hζ' ht he) _)
    rw [ite_eq_left (show B i from he)]
    refine (variation_one (hp₁ i) hq (hp i) (sequence_nonneg (degree_nonneg n hζ))).trans ?_
    exact le_add_of_nonneg_left (add_nonneg (variation_nonneg _ _) (comparison_nonneg n hζ η))
  refine (variation_average hw hw₁ hp₁ hq).trans ?_
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)).trans_eq ?_
  simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, ← sum_mul, hw₁, one_mul]
  unfold prob
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hbi : B i
  · exact (ite_eq_left hbi).trans (ite_eq_left hbi).symm
  exact (ite_eq_right hbi).trans (ite_eq_right hbi).symm

private lemma tight_scale {ζ : ℕ → ℝ} (hζ : ∀ᶠ n in atTop, 0 < ζ n)
    (hzeta : Tendsto ζ atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop) (C : ℝ) :
    Tendsto (fun n => C / Real.sqrt (n * ζ n ^ 3)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 4 * (C / Real.sqrt (n * ζ n ^ 3)) ^ 2)
      atTop (𝓝 0) := by
  refine ⟨(Real.tendsto_sqrt_atTop.comp hlarge).const_div_atTop C, ?_⟩
  have h := hzeta.const_mul (C^2)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [hζ, eventually_gt_atTop 0] with n hz hn
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

end Histogram

theorem histogram_mixture {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] (ζ : ℕ → ℝ)
    (w : ∀ n, Ω n → ℝ) (s u : ∀ n, Ω n → ℕ) (p : ∀ n, Ω n → (ℕ → ℕ) → ℝ)
    (hw : ∀ n i, 0 ≤ w n i) (hw₁ : ∀ n, ∑ i, w n i = 1)
    (hp : ∀ n i y, 0 ≤ p n i y) (hp₁ : ∀ n i, HasSum (p n i) 1)
    (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hzeta : Tendsto ζ atTop (𝓝 0))
    (hlarge : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ 3) atTop atTop)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      prob (w n) (fun i => ¬ nearProfile (s n i) (u n i) n (ζ n)
        (C / Real.sqrt (n * ζ n ^ 3))) ≤ ε)
    (hsimple : Tendsto (fun n => ∑ i, w n i * variation (p n i)
      (completeMass (s n i) (u n i) (u n i))) atTop (𝓝 0)) :
    Tendsto (fun n => variation (fun y => ∑ i, w n i * p n i y)
      (poissonSequence (degreeRates n (ζ n)))) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro ε hε
    exact Eventually.of_forall fun _ => hε.trans_le (Histogram.variation_nonneg _ _)
  intro ε hε
  have he : 0 < ε/4 := by positivity
  obtain ⟨C,_,hC⟩ := htight (ε/4) he
  obtain ⟨heta, hsmall⟩ := Histogram.tight_scale hζ hzeta hlarge C
  have ht := Histogram.tolerance_limit heta
  have herr := Histogram.comparison_limit hzeta hlarge hsmall
  filter_upwards [hζ, eventually_gt_atTop 0,
    hzeta.eventually_lt_const (show (0:ℝ)<1/32 by norm_num),
    ht.eventually_lt_const (show (0:ℝ)<1/4 by norm_num),
    herr.eventually_lt_const he, hsimple.eventually_lt_const he, hC]
    with n hpos hn hsmall htolerance herror hdev hbad
  have h := Histogram.profile_average (s n) (u n) (hw n) (hw₁ n) (hp n) (hp₁ n)
    hn hpos hsmall.le htolerance.le
  exact h.trans_lt (by linarith only [herror, hdev, hbad, hε])

end

end CliqueSubdivisions
