module

public import ReceiverTest.CellWeights

@[expose] public section

namespace ReceiverTest.Dense.Cell

open Finset Score
open scoped Classical

noncomputable section

namespace Mass

variable (w : Mass) {u v r : ℝ}

lemma center_sq (u v : ℝ) : w.center (· ^ 2) u v = w.var u v := by
  unfold center var
  generalize ht : w.mean u v = t
  simp only [mean,raw,id_eq] at ht
  unfold raw
  dsimp only
  linear_combination t^2 * w.total - 2*t * ht

lemma var_upper (d : Dir u v r) : w.var u v ≤ w.active*(4*r^2) := by
  refine (sub_le_self _ (sq_nonneg _)).trans ((le_abs_self _).trans ?_)
  apply w.raw_bound d
  intro z hz
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_abs z,pow_le_pow_left₀ (abs_nonneg _) hz 2]

lemma centered_error (u v : ℝ) :
    w.center R₂ u v = w.Z u v * Real.exp (-(w.mean u v)) - 1 := by
  rw [w.Z_formula]
  unfold center
  generalize ht : w.mean u v = t
  simp only [mean,raw,id_eq] at ht
  simp only [R₂,R₁,sub_eq_add_neg,Real.exp_add]
  linear_combination (t-1) * w.total - ht

lemma centered_fourth (u v : ℝ) :
    w.center R₄ u v = w.center R₂ u v - w.var u v/2 - w.center (· ^ 3) u v/6 := by
  rw [← w.center_sq]
  unfold center R₄ R₃
  ring

lemma centered_nonneg (u v : ℝ) : 0 ≤ w.center R₂ u v := by
  have he (t) : 0 ≤ R₂ t := by unfold R₂ R₁;linarith [Real.add_one_le_exp t]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg w.hm (he _)) (mul_nonneg w.ha (he _)))
    (mul_nonneg w.hb (he _))) (mul_nonneg w.ho (he _))

lemma center_bound (d : Dir u v r) {f : ℝ → ℝ} {K : ℝ}
    (h : ∀ z, |z| ≤ 4*r → |f z| ≤ K*z^2) : |w.center f u v| ≤ K * w.var u v := by
  rw [← w.center_sq]
  unfold center
  dsimp only
  have he (z) (hz : |z| ≤ 2*r) : |f (z-w.mean u v)| ≤ K*(z-w.mean u v)^2 :=
    h _ ((abs_sub _ _).trans (by linarith [w.mean_small d]))
  have h₁ := mul_le_mul_of_nonneg_left (he _ d.both) w.hm
  have h₂ := mul_le_mul_of_nonneg_left (he _ d.left) w.ha
  have h₃ := mul_le_mul_of_nonneg_left (he _ d.right) w.hb
  have h₄ := mul_le_mul_of_nonneg_left
    (h (-(w.mean u v)) (by rw [abs_neg];linarith [d.nonneg,w.mean_small d])) w.ho
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_))
  simp only [abs_mul,abs_of_nonneg w.hm,abs_of_nonneg w.ha,abs_of_nonneg w.hb,abs_of_nonneg w.ho]
  linarith

lemma log_center (d : Dir u v r) :
    Real.log (w.Z u v) - w.mean u v = Real.log (1+w.center R₂ u v) := by
  rw [w.centered_error,add_sub_cancel,Real.log_mul (w.Z_pos d).ne' (Real.exp_pos _).ne',
    Real.log_exp,sub_eq_add_neg]

lemma centered_sq_bound (d : Dir u v r) :
    (w.center R₂ u v)^2 ≤ 104976 * w.active * r^4 := by
  have h := w.center_bound d (f := R₂) (K := 81)
    (fun z hz => remainder₂ (by linarith [d.hr]))
  have hs := h.trans (mul_le_mul_of_nonneg_left (w.var_upper d) (by norm_num : (0:ℝ)≤81))
  have h' := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at h'
  have hh := mul_le_mul_of_nonneg_right w.active_le (mul_nonneg w.active_nonneg
    (show 0 ≤ r^4 by positivity))
  nlinarith

lemma fourth_error (d : Dir u v r) :
    |w.center R₄ u v| ≤ 5184 * w.active * r^4 := by
  refine (w.center_bound d (f := R₄) (K := 1296*r^2)
    (fun z hz => small₄ hz d.hr)).trans ?_
  have h := mul_le_mul_of_nonneg_left (w.var_upper d) (show 0 ≤ 1296*r^2 by positivity)
  linarith

lemma centered_cubic (d : Dir u v r) :
    |2*(Real.log (w.Z u v) - w.mean u v) - w.var u v - w.center (· ^ 3) u v/3| ≤
      220320 * w.active * r^4 := by
  have h₁ := (log_quadratic (w.centered_nonneg u v)).trans (w.centered_sq_bound d)
  have h₂ := w.fourth_error d
  rw [w.centered_fourth] at h₂
  rw [w.log_center d]
  obtain ⟨ha,hb⟩ := abs_le.mp h₁
  obtain ⟨hc,hd⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Mass

end

end ReceiverTest.Dense.Cell
