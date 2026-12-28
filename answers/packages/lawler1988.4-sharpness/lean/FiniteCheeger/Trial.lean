module

public import FiniteCheeger.Path

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteCheeger

variable {r : ℝ}

private theorem curveLt (hr : 0 < r) (hu : r < 1) :
    curve r * first r < forward r := by
  have h := diffPos hr hu
  unfold curve first forward
  field_simp
  nlinarith

private theorem errors (hr : 0 < r) (hu : r < 1) (N : ℕ) :
    curve r < trial N r ∧ trial N r ≤ curve r + 1 / ((N:ℝ)+1) := by
  have hp := (pathRates hr hu 0).1
  have h0 : 1 ≤ first r := by
    rw [first,le_div_iff₀ (diffPos hr hu)]
    nlinarith
  have h1 : forward r ≤ 1 := by
    rw [forward,div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : 0 ≤ curve r * first r := mul_nonneg (by unfold curve; positivity) hp.le
  have h3 : (1:ℝ) ≤ 1 / (N+1 : ℝ) * (N + first r) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  have hd : (0:ℝ) < N + first r := by positivity
  rw [trial,lt_div_iff₀ hd,div_le_iff₀ hd]
  constructor
  · linarith only [curveLt hr hu]
  linarith only [h1,h2,h3]

/-- Geometric trial and its finite length error, `thm:trial`. -/
theorem pathTrial {r : ℝ} (hr : 0 < r) (hu : r < 1) (N : ℕ) :
    volume N r (fun i => (r^i)^2) = N + first r ∧
    power N r (fun i => r^i) 0 = N * curve r + forward r ∧
    curve r < trial N r ∧ trial N r ≤ curve r + 1 / ((N:ℝ)+1) := by
  have he (i : ℕ) : edge r i * (r^i - r^(i+1))^2 = curve r := by
    unfold edge scale forward curve
    rw [pow_succ]
    field_simp
    ring
  have hn (i : ℕ) : scale r i * (r^i)^2 = 1 := by
    unfold scale
    field_simp
  refine ⟨?_,?_,errors hr hu N⟩
  · simp [volume,hn,add_comm]
  · simp only [power,he,sub_zero,sum_const,card_range,nsmul_eq_mul]
    rw [edge,mul_assoc,hn,mul_one]

/-- An antisymmetric trial at the same Rayleigh quotient, `thm:odd`. -/
theorem twinTrial {r : ℝ} (hr : 0 < r) (hu : r < 1) (N : ℕ) (L : ℝ) :
    total N r L (fun i => r^i) (fun i => -(r^i)) 0 = 0 ∧
    (power N r (fun i => r^i) 0 + power N r (fun i => -(r^i)) 0) /
      total N r L (fun i => (r^i)^2) (fun i => (-(r^i))^2) 0 = trial N r := by
  constructor
  · simp [total,volume]
    ring
  have hpow : power N r (fun i => -(r^i)) 0 = power N r (fun i => r^i) 0 := by
    simp [power]
    exact sum_congr rfl fun i _ => by ring
  obtain ⟨hm,he,_⟩ := pathTrial hr hu N
  simp only [total,neg_sq,mul_zero,add_zero,hpow,he,hm,trial]
  rw [← two_mul,← two_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

end FiniteCheeger
