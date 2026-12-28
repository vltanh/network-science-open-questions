module

public import ReplicaBalance.Rate

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace ReplicaBalance


open Real

variable {m n : ℕ}

lemma identify {i j : Fin n} (h : i ≠ j) {ρ : ℝ}
    (hρ : ∀ Q : Fin n → Fin n → ℝ, (∀ l, Q l l = 0) →
      ∀ s, smooth (quadratic Q) s = ρ * quadratic Q s) : ρ = corr i j := by
  let Q := fun a b => if i = a then (if j = b then (1 : ℝ) else 0) else 0
  have hd (l : Fin n) : Q l l = 0 := by
    unfold Q
    split
    · subst l
      simp [h.symm]
    · rfl
  have he : quadratic Q = (fun s => (1 : ℝ) * (vec s i : ℝ) * (vec s j : ℝ)) := by
    funext s
    simp [quadratic, Q, ite_mul]
  have ha := hρ Q hd (fun _ => false)
  rw [he, smooth_edge] at ha
  simpa [vec, bit] using ha.symm

lemma log_compare (H P : Spin n → ℝ) (c a : ℝ) (hc : 0 < c)
    (h : ∀ s, H s ≤ P s + a) :
    log (c * partition H) - log (c * partition P) ≤ a := by
  have hp := mul_pos hc (partition_pos P)
  have hZ : c * partition H ≤ c * partition P * exp a := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [partition, partition, Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => (exp_le_exp.mpr (h s)).trans_eq (exp_add _ _)
  have hu := log_le_log (mul_pos hc (partition_pos H)) hZ
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp] at hu
  linarith

/-- Uniform pressure error for each quadratic interaction on the spin cube. See `thm:pressure`. -/
theorem pressure {m : ℕ} (hm : 0 < m) (Q : Fin (2*m) → Fin (2*m) → ℝ)
    (hq : ∀ i, Q i i = 0) {M : ℝ} (hp : 0 ≤ M) (hM : ∀ s, quadratic Q s ≤ M) :
    0 ≤ Real.log (central m * partition (quadratic Q)) -
      avg (fun θ => Real.log (sectionSum (quadratic Q) θ)) ∧
    (2*m : ℝ) * (Real.log (central m * partition (quadratic Q)) -
      avg (fun θ => Real.log (sectionSum (quadratic Q) θ)))^2 ≤ 4*M^2 := by
  obtain ⟨ρ, hρ⟩ := contraction hm
  let i : Fin (2*m) := ⟨0, by omega⟩
  let j : Fin (2*m) := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have he := identify hij hρ
  have hd : 0 ≤ 1 - ρ := by rw [he]; exact (corr_loss i j).1
  have hr : (2*m : ℝ) * (1-ρ)^2 ≤ 4 := by rw [he]; exact corr_rate i j
  have hg := gauge_bound (quadratic Q)
  have h := log_compare (quadratic Q) (smooth (quadratic Q)) (central m) ((1-ρ)*M)
    (central_pos m) (by
      intro s
      rw [hρ Q hq]
      linarith [mul_le_mul_of_nonneg_left (hM s) hd])
  have hlo := sub_nonneg.mpr hg.2
  have hhi := le_trans (sub_le_sub_left hg.1 (log (central m * partition (quadratic Q)))) h
  refine ⟨hlo, le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo hhi 2)
    (by positivity : (0 : ℝ) ≤ 2*m)) ?_⟩
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr (pow_nonneg hp _)

end ReplicaBalance
