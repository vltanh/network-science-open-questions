module

public import ReceiverTest.ColumnIntegrals
public import ReceiverTest.LogSeries

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

def repeated (k : ℕ) := 2*(k:ℝ)^2*((k:ℝ)-1)

lemma repeated_nonneg (k : ℕ) : 0 ≤ repeated k := by
  by_cases hk : k = 0
  · simp [hk,repeated]
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h₁)

lemma repeated_large (k : ℕ) (hk : 2 ≤ k) : (k:ℝ)^3 ≤ repeated k := by
  have h₁ : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold repeated
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (k:ℝ))]

private lemma repeated_identity (d : ℝ) (k : ℕ) :
    prob d (k+2)*repeated (k+2) = 2*d^2*(prob d k*k+2*prob d k) := by
  have he := prob_step d (k+1)
  push_cast at he
  unfold repeated
  push_cast
  calc
    _ = 2*((k:ℝ)+2)*((prob d (k+2)*(k+1+1))*(k+1)) := by ring
    _ = _ := by rw [he,mul_assoc d,prob_step]; ring

private lemma repeated_sum (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k * repeated k) (2*d^2*(d+2)) := by
  rw [← hasSum_nat_add_iff' 2]
  have hz : (∑ k ∈ range 2, prob d k*repeated k) = 0 := by
    simp [Finset.sum_range_succ,repeated]
  rw [hz,sub_zero]
  have h := ((prob_first d hd).add ((poissonMean d hd).1.mul_left 2)).mul_left (2*d^2)
  rw [mul_one] at h
  exact h.congr_fun (repeated_identity d)

lemma repeated_estimate {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℕ) (d : ℝ) (hd : 0 < d) (hl : HasLaw Y (poissonMeasure d.toNNReal) P) :
    MeanBound P (fun ω => repeated (Y ω)) (2*d^2*(d+2)) := by
  have hs := repeated_sum d hd
  have hi : Integrable repeated (poissonMeasure d.toNNReal) := by
    rw [integrable_poissonMeasure_iff,Real.coe_toNNReal _ hd.le]
    simp only [Real.norm_eq_abs,abs_of_nonneg (repeated_nonneg _)]
    exact hs.summable
  have he : (∫ k, repeated k ∂poissonMeasure d.toNNReal) = 2*d^2*(d+2) := by
    rw [integral_poissonMeasure,Real.coe_toNNReal _ hd.le]
    simp only [smul_eq_mul]
    exact hs.tsum_eq
  exact ⟨fun _ => repeated_nonneg _,hl.integrable_comp hi,
    ((hl.integral_comp hi.aestronglyMeasurable).trans he).le⟩

def width (C : ℝ) := 3+C^2

def charge (u v : ℝ) := (1+(|u|+|v|))^2 * |u-v|

lemma charge_nonneg (u v : ℝ) : 0 ≤ charge u v := by unfold charge; positivity

lemma charge_bound {C x p X : ℝ} (hx : 0 < x) (hx' : x ≤ C^2)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hX : X = 0 ∨ X = 1) (Y : ℕ) :
    charge (X-p) ((Y:ℝ)-x) ≤ width C ^3 * (|X-Y|+|p-x|+repeated Y) := by
  have h₁ : |X-p| ≤ 1 := by
    rcases hX with h|h <;> rw [abs_le,h] <;> constructor <;> linarith
  have h₂ : |(Y:ℝ)-x| ≤ (Y:ℝ)+x := by
    rw [abs_le];constructor <;> linarith [Nat.cast_nonneg (α := ℝ) Y]
  have h₃ := abs_sub (X-p) ((Y:ℝ)-x)
  have hw : 1 ≤ width C := by unfold width; nlinarith
  unfold charge
  by_cases hy : Y ≤ 1
  · have h₄ : (Y:ℝ) ≤ 1 := by exact_mod_cast hy
    have h₅ : 1+(|X-p|+|(Y:ℝ)-x|) ≤ width C := by unfold width; linarith
    have h₆ : |X-p-((Y:ℝ)-x)| ≤ |X-Y|+|p-x|+repeated Y := by
      rw [show X-p-((Y:ℝ)-x) = (X-Y)-(p-x) by ring]
      exact (abs_sub _ _).trans (le_add_of_nonneg_right (repeated_nonneg Y))
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) h₅ 2).trans
      (pow_le_pow_right₀ hw (by norm_num))) h₆ (by positivity) (by positivity)
  have h₄ : 2 ≤ Y := by omega
  have h₅ : (2:ℝ) ≤ Y := by exact_mod_cast h₄
  have h₆ : 1+(|X-p|+|(Y:ℝ)-x|) ≤ width C*Y := by
    unfold width
    nlinarith [mul_le_mul_of_nonneg_right h₅ (sq_nonneg C)]
  calc
    _ ≤ (width C*Y)^2 * (width C*Y) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h₆ 2) (by linarith) (by positivity) (by positivity)
    _ = width C^3 * (Y:ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((repeated_large Y h₄).trans (le_add_of_nonneg_left (by positivity))) (by positivity)

end ColumnCenter

end ReceiverTest
