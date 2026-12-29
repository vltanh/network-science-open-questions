module

public import DisjointDensity.Structure

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V C : Type}

/-- A near-maximum density forces coverage, few missing arcs and approximate balance. See `lem:deficit`. -/
theorem deficit (s t q e M B : ℕ) (hs : 0 < s) (ht : 0 < t)
    (hn : s + t ≤ 2*M) (he : e + q = s*t) (hb : 4*B < M)
    (hm : Meets M B ((e : ℝ) / Real.sqrt ((s : ℝ)*t))) :
    s + t = 2*M ∧ q ≤ 2*B ∧ M^2 ≤ s*t + 4*B := by
  let z := Real.sqrt ((s : ℝ)*t)
  have hz : 0 < z := by unfold z; positivity
  have hz2 : z^2 = (s : ℝ)*t := Real.sq_sqrt (by positivity)
  have hu : 2*z ≤ (s : ℝ)+t := by
    nlinarith [sq_nonneg ((s : ℝ)-t)]
  have hn' : (s : ℝ)+t ≤ 2*M := by exact_mod_cast hn
  have hl : z ≤ (M : ℝ) := by linarith
  have he' : (e : ℝ)+q = s*t := by exact_mod_cast he
  let d : ℝ := e / z
  have heq : d*z = e := div_mul_cancel₀ _ hz.ne'
  have hd : d ≤ z := by nlinarith
  change (M : ℝ)^2 ≤ 2 * B + M * d at hm
  have hh : (M : ℝ)^2 ≤ 2 * B + M * z := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    have hlt : s + t + 1 ≤ 2*M := by omega
    have hlt' : (s : ℝ) + t + 1 ≤ 2*M := by exact_mod_cast hlt
    have hb' : 4*(B : ℝ) < M := by exact_mod_cast hb
    have hgap : 2*z + 1 ≤ 2*(M : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α := ℝ) M)]
  · have hq : (q : ℝ) ≤ 2*B := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hd)]
    exact_mod_cast hq
  · have hm2 : (M : ℝ)^2 ≤ s*t + 4*B := by nlinarith [sq_nonneg ((M : ℝ)-z)]
    exact_mod_cast hm2

end DisjointDensity
