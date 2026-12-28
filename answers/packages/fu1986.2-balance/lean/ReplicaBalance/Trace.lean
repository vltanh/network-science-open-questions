module

public import ReplicaBalance.Extremal

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace ReplicaBalance


lemma central_pos (m : ℕ) : 0 < central m := by
  have := Nat.centralBinom_pos m
  unfold central
  positivity

lemma central_lower (m : ℕ) : 1 / (2*m+1 : ℝ) ≤ central m := by
  rw [central, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    pow_mul, show (2 : ℝ)^2 = 4 from by norm_num, mul_comm]
  exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom m

lemma site_symmetric {k : ℕ} (Q : Fin k → Fin k → ℝ) (s : Spin k) :
    site Q (flip s) = site Q s := by
  simp [site, quadratic]

lemma site_positive {k : ℕ} (Q : Fin k → Fin k → ℝ) (s : Spin k) : 0 < site Q s :=
  Real.exp_pos _

lemma subtrace {k n : ℕ} (w : Spin k → ℝ) (hw : ∀ s, 0 ≤ w s) :
    restricted n w ≤ full n w := by
  have h : full n w = ∏ _ : Fin n, ∑ s, w s := by simp [full]
  rw [h, Fintype.prod_sum (fun (_ : Fin n) (s : Spin k) => w s)]
  apply Finset.sum_le_sum
  intro σ _
  split
  · exact le_rfl
  · exact Finset.prod_nonneg fun i _ => hw _

/-- The pressure loss is uniformly bounded for all real replica matrices. See `thm:replica`. -/
theorem replica {k : ℕ} (Q : Fin k → Fin k → ℝ) (m : ℕ) :
    0 ≤ Real.log (full (2*m) (site Q)) - Real.log (restricted (2*m) (site Q)) ∧
    Real.log (full (2*m) (site Q)) - Real.log (restricted (2*m) (site Q)) ≤
      k * Real.log (2*m+1 : ℝ) := by
  have hp : 0 < full (2*m) (site Q) :=
    pow_pos (Finset.sum_pos (fun s _ => site_positive Q s) Finset.univ_nonempty) _
  have hd : 0 < (2*m+1 : ℝ) := by positivity
  have hl : (1/(2*m+1 : ℝ))^k * full (2*m) (site Q) ≤ restricted (2*m) (site Q) :=
    le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (central_lower m) k) hp.le)
      (extremal _ (site_symmetric Q) m)
  have hx : 0 < (1/(2*m+1 : ℝ))^k * full (2*m) (site Q) := by positivity
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log (hx.trans_le hl)
      (subtrace _ fun s => (site_positive Q s).le))
  · have h := Real.log_le_log hx hl
    rw [Real.log_mul (by positivity) hp.ne', Real.log_pow, Real.log_div one_ne_zero hd.ne',
      Real.log_one] at h
    linarith

end ReplicaBalance
