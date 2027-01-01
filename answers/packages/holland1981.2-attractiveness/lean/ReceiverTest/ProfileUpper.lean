module

public import ReceiverTest.LockedFit
public import ReceiverTest.DyadGain

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Margins

variable {n : ℕ} (A : Digraph n)

def error (Δ : ℝ) := 24*((1+Δ)^2 + mutualCount A)*(1+Real.log n)

private lemma small_error {Δ : ℝ} (hn : 0 < n)
    (hs : remaining A < 12*(1+Δ)^2) :
    arcCount A*(1+2*Real.log n) ≤ error A Δ := by
  have hm := mutual_nonneg A
  have h₁ := log_n hn
  unfold remaining at hs
  calc
    _ ≤ (12*(1+Δ)^2 + 2*mutualCount A)*(1+2*Real.log n) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by
      unfold error
      nlinarith [mul_nonneg hm h₁, sq_nonneg (1+Δ)]

private lemma large_error (Δ : ℝ) (hn : 0 < n) :
    4*mutualCount A*(1+Real.log n) + 5*(1+Δ)^2 ≤ error A Δ := by
  have hm := mutual_nonneg A
  have h₁ := log_n hn
  unfold error
  nlinarith [mul_nonneg hm h₁, mul_nonneg (sq_nonneg (1+Δ)) h₁]

private lemma f_total :
    f (arcCount A) ≤ arcCount A*(2*Real.log n) := by
  rcases (arcCount_nonneg A).eq_or_lt with h|h
  · simp [← h, f]
  exact mul_le_mul_of_nonneg_left (by simpa using log_power h 2 (arcCount_bound A)) h.le

private lemma f_residual_total (ht : 0 < remaining A) :
    f (arcCount A) - f (remaining A) + 2*mutualCount A ≤
      4*mutualCount A*(1+Real.log n) := by
  have hm := mutual_nonneg A
  have hp : 0 < arcCount A := by unfold remaining at ht; linarith
  have h₁ : Real.log (arcCount A) ≤ 2*Real.log n := by
    simpa using log_power hp 2 (arcCount_bound A)
  have h₂ := f_tangent ht.le hp
  rw [show arcCount A - remaining A = 2*mutualCount A by unfold remaining; ring] at h₂
  linarith [mul_le_mul_of_nonneg_left h₁ hm]

private lemma f_residual_out :
    ∑ i, f (residualOut A i) ≤ ∑ i, f (out A i) :=
  sum_le_sum fun i _ => f_compare (residual_nonneg A i).1 (out_integral A i)
    (sub_le_self _ (paired_bound A i).1)

private lemma f_residual_in :
    ∑ i, f (residualIn A i) ≤ ∑ i, f (incoming A i) :=
  sum_le_sum fun i _ => f_compare (residual_nonneg A i).2 (in_integral A i)
    (sub_le_self _ (paired_bound A i).1)

lemma upper_full (hn : 0 < n) {Δ : ℝ} (hΔ : validMargin A Δ)
    (a b : Fin n → ℝ) (ρ : ℝ) :
    fitLog A a b ρ ≤ fullValue (out A) (incoming A) (arcCount A) + error A Δ := by
  have hd := nonnegative_delta A hn hΔ
  by_cases h : 12*(1+Δ)^2 ≤ remaining A
  · have hp : 0 < remaining A := lt_of_lt_of_le (by positivity) h
    refine le_trans (large_full A hn hΔ h a b ρ) ?_
    unfold fullValue
    linarith only [f_residual_out A, f_residual_in A, f_residual_total A hp,
      large_error A Δ hn, show remaining A = arcCount A - 2*mutualCount A from rfl]
  · refine le_trans (fitLog_nonpos A a b ρ) ?_
    unfold fullValue
    have h₁ := sum_nonneg (s := univ) fun i _ => f_nonneg (out_integral A i)
    have h₂ := sum_nonneg (s := univ) fun i _ => f_nonneg (in_integral A i)
    linarith only [h₁,h₂,small_error A hn (lt_of_not_ge h),f_total A]

lemma upper_sender (hn : 0 < n) {Δ : ℝ} (hΔ : validMargin A Δ)
    (a : Fin n → ℝ) (ρ : ℝ) :
    fitLog A a 0 ρ ≤ senderValue (out A) (arcCount A) + error A Δ := by
  have hd := nonnegative_delta A hn hΔ
  have hl := log_n hn
  by_cases h : 12*(1+Δ)^2 ≤ remaining A
  · refine le_trans (large_sender A hn hΔ h a ρ) ?_
    unfold senderValue remaining
    linarith only [f_residual_out A,large_error A Δ hn,mutual_nonneg A,
      mul_nonneg (mutual_nonneg A) hl]
  · refine le_trans (fitLog_nonpos A a 0 ρ) ?_
    unfold senderValue
    have h₁ := sum_nonneg (s := univ) fun i _ => f_nonneg (out_integral A i)
    linarith only [h₁,small_error A hn (lt_of_not_ge h),mul_nonneg (arcCount_nonneg A) hl]

end Margins

end ReceiverTest
