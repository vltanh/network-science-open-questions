module

public import LateClique.ScheduleMass

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d j i r : ℕ} {E U : EdgeSet k} {σ : Schedule k}


def lawMean (E : EdgeSet k) (f : Schedule k → ℝ) : ℝ :=
  ∑' σ, scheduleProb E σ * f σ

lemma lawMean_sum (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) {f : Schedule k → ℝ}
    (hf : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) :
    HasSum (fun σ => scheduleProb E σ * f σ) (lawMean E f) := by
  have hn := scheduleProb_nonneg hk hd he
  exact (((scheduleLaw hk hd E he).2.2.1).summable.of_nonneg_of_le
    (fun σ => mul_nonneg (hn σ) (hf σ).1)
    (fun σ => mul_le_of_le_one_right (hn σ) (hf σ).2)).hasSum

lemma lawMean_range (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) {f : Schedule k → ℝ}
    (hf : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) : 0 ≤ lawMean E f ∧ lawMean E f ≤ 1 := by
  have hn := scheduleProb_nonneg hk hd he
  exact ⟨tsum_nonneg (fun σ => mul_nonneg (hn _) (hf σ).1),
    hasSum_le (fun σ => mul_le_of_le_one_right (hn σ) (hf σ).2)
      (lawMean_sum hk hd he hf) ((scheduleLaw hk hd E he).2.2.1)⟩

lemma lawMean_compl (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) {f : Schedule k → ℝ}
    (hf : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) :
    lawMean E (fun σ => 1 - f σ) = 1 - lawMean E f := by
  unfold lawMean
  apply HasSum.tsum_eq
  apply (((scheduleLaw hk hd E he).2.2.1).sub (lawMean_sum hk hd he hf)).congr_fun
  intro σ
  rw [mul_sub,mul_one]

/-- The truncation error for every bounded test is controlled by one tail probability. -/
lemma lawMean_lower (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) (j : ℕ)
    {f : Schedule k → ℝ} (hf : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) :
    normalizer E / rising 0 j k * (lawMean E f - (1 - scaled E j / normalizer E)) ≤
      scheduleMean E E j f := by
  have hd' : 1 ≤ d := by omega
  have h := (lawMean_sum hk hd he hf).sub (schedule_partial hk hd' he j f)
  have h' := ((scheduleLaw hk hd E he).2.2.1).sub (schedule_cdf hk hd' he j)
  have hlt : lawMean E f - rising 0 j k * scheduleMean E E j f / normalizer E ≤
      1 - scaled E j / normalizer E := by
    apply hasSum_le _ h h'
    intro σ
    split
    · simp
    simpa only [sub_zero] using mul_le_of_le_one_right (scheduleProb_nonneg hk hd he σ)
      (hf σ).2
  rw [div_mul_eq_mul_div,div_le_iff₀ (rising_pos _ _ _),mul_comm,mul_comm (scheduleMean _ _ _ _),
    ← le_div_iff₀ (normalizer_pos hk hd he)]
  linarith

end LateClique
