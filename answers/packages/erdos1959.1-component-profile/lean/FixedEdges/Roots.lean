module

public import FixedEdges.Comparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The nontrivial saddle point and the signs of the denominators. -/

public noncomputable section
open Real Set
namespace FixedEdges

variable {q d : ℝ}

private lemma increase (f g : ℝ → ℝ) (h : ∀ x, 0 < x → HasDerivAt f (g x) x)
    {a b : ℝ} (ha : 0 < a) (hb : a < b) (hp : ∀ x ∈ Ioo a b, 0 < g x) :
    f a < f b := by
  obtain ⟨x, hx, hs⟩ := exists_hasDerivAt_eq_slope f g hb
    (fun y hy => (h y (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => h y (ha.trans hy.1))
  have hs' := hp x hx
  rw [hs] at hs'
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hb)).mp hs')

private lemma upper_log (hq : 0 < q) (hq' : q < 1) :
    q^2 - 1 - 2*q*log q < 0 := by
  let f := fun x => x^2 - 1 - 2*x*log x
  let g := fun x => 2*(x - 1 - log x)
  have h : ∀ x, 0 < x → HasDerivAt f (g x) x := by
    intro x hx
    have hd := hasDerivAt_id' x
    have hc := (((hd.pow 2).sub_const 1).sub
      ((hd.const_mul 2).mul (Real.hasDerivAt_log hx.ne')))
    convert! hc using 1
    simp [g, hx.ne']
    ring
  have hp : ∀ x ∈ Ioo q 1, 0 < g x := by
    intro x hx
    exact mul_pos (by norm_num) (sub_pos.mpr (log_lt_sub_one_of_pos (hq.trans hx.1) hx.2.ne))
  simpa [f] using increase f g h hq hq' hp

private lemma lower_log (hq : 0 < q) (hq' : q < 1) :
    (1+q)*log q + 2*(1-q) < 0 := by
  let f := fun x => (1+x)*log x + 2*(1-x)
  let g := fun x => log x + x⁻¹ - 1
  have h : ∀ x, 0 < x → HasDerivAt f (g x) x := by
    intro x hx
    have hd := hasDerivAt_id' x
    have hc := ((hd.const_add 1).mul (Real.hasDerivAt_log hx.ne')).add
      ((hd.const_sub 1).const_mul 2)
    convert! hc using 1
    unfold g
    field_simp
    ring
  have hp : ∀ x ∈ Ioo q 1, 0 < g x := by
    intro x hx
    have h₀ := hq.trans hx.1
    have h₁ := log_lt_sub_one_of_pos (inv_pos.mpr h₀)
      (ne_of_gt (one_lt_inv₀ h₀ |>.mpr hx.2))
    rw [log_inv] at h₁
    dsimp [g]
    linarith
  simpa [f] using increase f g h hq hq' hp

/-- The outside mean is subcritical and the giant's average degree exceeds two. -/
theorem saddle_signs (hq : 0 < q) (hq' : q < 1) (hr : log q = -d*(1-q)) :
    0 < 1+q-2*d*q ∧ d*q < 1 ∧ 2 < d*(1+q) := by
  have hl := lower_log hq hq'
  have hu := upper_log hq hq'
  rw [hr] at hl hu
  have hu' : 0 < (1-q)*(1+q-2*d*q) := by linarith
  have hl' : 0 < (1-q)*(d*(1+q)-2) := by linarith
  have hu'' := pos_of_mul_pos_right hu' (sub_nonneg.mpr hq'.le)
  exact ⟨hu'', by linarith, sub_pos.mp (pos_of_mul_pos_right hl' (sub_nonneg.mpr hq'.le))⟩

private lemma log_eq_deriv (d x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => log y + d*(1-y)) (x⁻¹-d) x := by
  convert! (Real.hasDerivAt_log hx.ne').add
    (((hasDerivAt_id' x).const_sub 1).const_mul d) using 1
  ring

private lemma ordered {r : ℝ} (hd : 0 < d) (hq : 0 < q) (hqr : q < r) (hr : d*r < 1) :
    log q + d*(1-q) < log r + d*(1-r) := by
  apply increase _ _ (log_eq_deriv d) hq hqr
  intro x hx
  have hx₀ := hq.trans hx.1
  rw [sub_pos, ← one_div, lt_div_iff₀ hx₀]
  exact (mul_lt_mul_of_pos_left hx.2 hd).trans hr

/-- The nontrivial solution of the extinction equation. -/
theorem saddle_root (hd : 1 < d) :
    ∃! q : ℝ, 0 < q ∧ q < 1 ∧ log q = -d*(1-q) := by
  let f := fun y => log y + d*(1-y)
  have hd₀ : 0 < d := by linarith
  have ha : exp (-d) < d⁻¹ := by
    rw [exp_neg]
    exact (inv_lt_inv₀ (exp_pos d) hd₀).mpr (by linarith [add_one_lt_exp hd₀.ne'])
  have hf : ContinuousOn f (Icc (exp (-d)) d⁻¹) :=
    fun x hx => (log_eq_deriv d x ((exp_pos _).trans_le hx.1)).continuousAt.continuousWithinAt
  have h₀ : f (exp (-d)) < 0 := by
    dsimp [f]
    rw [log_exp]
    nlinarith [exp_pos (-d)]
  have h₁ : 0 < f d⁻¹ := by
    dsimp [f]
    rw [log_inv, mul_sub, mul_inv_cancel₀ hd₀.ne']
    linarith [log_lt_sub_one_of_pos hd₀ hd.ne']
  obtain ⟨q, hq, he⟩ := intermediate_value_Ioo ha.le hf (show (0:ℝ) ∈ Ioo _ _ from ⟨h₀, h₁⟩)
  have hq₀ := (exp_pos _).trans hq.1
  have hq₁ := hq.2.trans (inv_lt_one_of_one_lt₀ hd)
  dsimp [f] at he
  have hq₂ : log q = -d*(1-q) := by linarith
  refine ⟨q, ⟨hq₀, hq₁, hq₂⟩, ?_⟩
  rintro r ⟨hr₀, hr₁, hr₂⟩
  rcases lt_trichotomy r q with h|h|h
  · linarith [ordered hd₀ hr₀ h (saddle_signs hq₀ hq₁ hq₂).2.1]
  · exact h
  · linarith [ordered hd₀ hq₀ h (saddle_signs hr₀ hr₁ hr₂).2.1]

end FixedEdges
