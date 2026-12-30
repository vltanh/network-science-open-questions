module

public import Quilt.Costs

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace Quilt


lemma area_nonneg (a : Cell) : 0 ≤ area a :=
  (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (area_lower a)

private lemma shares (a b c d y : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b+c+3/100*d ≤ a) (h₁ : b ≤ 98/100*a) (h₂ : c ≤ 98/100*a)
    (hd : 0 ≤ d) (hy : a - d/500 ≤ y) :
    ∃ u : ℝ, 1/100 ≤ u ∧ u ≤ 99/100 ∧ b ≤ u*y ∧ c ≤ (1-u)*y := by
  have hp : 0 < y := by linarith
  refine ⟨max (1/100) (b/y), le_max_left _ _, ?_, ?_, ?_⟩
  · refine max_le (by norm_num) ((div_le_iff₀ hp).mpr ?_)
    linarith
  · exact (div_le_iff₀ hp).mp (le_max_right _ _)
  · rw [← div_le_iff₀ hp, le_sub_comm]
    refine max_le (le_sub_comm.mp ?_) ?_
    · rw [div_le_iff₀ hp]
      linarith
    · rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hp]
      linarith

private lemma trim (f : Fork) (δ : ℝ)
    (eq : δ * area f.a = debit f / 1000) :
    area f.a - debit f / 500 ≤ (1-δ)^2 * area f.a ∧
    width f ≤ 20000 * δ * (2*f.a.g + f.a.p) := by
  have hw : 0 ≤ width f := by unfold width; linarith [f.hv, f.hk, f.a.hp]
  have hB : 0 < 2*f.a.g + f.a.p := by linarith [f.ha,f.a.hp]
  obtain ⟨h₁,h₂⟩ := stripBound f
  have hA := area_positive f
  constructor
  · linarith only [eq, mul_nonneg (sq_nonneg δ) hA.le]
  · apply le_of_mul_le_mul_right _ hA
    apply le_of_mul_le_mul_right _ hB
    linarith only [congrArg (fun x => x * (2*f.a.g+f.a.p)^2) eq,
      mul_le_mul_of_nonneg_right h₁ hA.le, mul_le_mul_of_nonneg_left h₂
        (mul_nonneg (debit_nonneg f) (by norm_num : (0:ℝ) ≤ 20))]

/-- Reserve proportional margins and give each child a bounded fraction. See `lem:allocation`. -/
theorem allocation (f : Fork) :
    ∃ δ u : ℝ, 0 ≤ δ ∧ δ < 1 ∧ 1/100 ≤ u ∧ u ≤ 99/100 ∧
      width f ≤ 20000 * δ * (2*f.a.g + f.a.p) ∧
      area f.b ≤ u * ((1-δ)^2 * area f.a) ∧
      area f.c ≤ (1-u) * ((1-δ)^2 * area f.a) := by
  have ha := area_positive f
  let δ := (debit f / 1000) / area f.a
  have eq : δ * area f.a = debit f / 1000 := div_mul_cancel₀ _ ha.ne'
  obtain ⟨h,h₁,h₂⟩ := areaBound f
  obtain ⟨hy,hw⟩ := trim f δ eq
  obtain ⟨u,hu,hu',hb,hc⟩ := shares _ _ _ _ _ ha
    (area_nonneg f.b) (area_nonneg f.c) h h₁ h₂ (debit_nonneg f) hy
  refine ⟨δ,u,?_,?_,hu,hu',hw,hb,hc⟩
  · exact div_nonneg (div_nonneg (debit_nonneg f) (by norm_num)) ha.le
  · apply lt_of_mul_lt_mul_right _ ha.le
    linarith only [eq,h,ha,area_nonneg f.b,area_nonneg f.c]

end Quilt
