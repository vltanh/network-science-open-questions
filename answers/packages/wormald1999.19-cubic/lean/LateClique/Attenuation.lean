module

public import LateClique.Potential

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique


def penalty (d k : ℝ) := d^2 * (k^2 + 2*k*d + 4*k)

def attenuation (d k B i : ℝ) :=
  exp (-(penalty d k) * (1 - 1/i + log i / B))

def correction (d k B i : ℝ) :=
  penalty d k * (1/i^2 + 1/(i*B))

lemma attenuation_pos (d k B i : ℝ) : 0 < attenuation d k B i := Real.exp_pos _

lemma attenuation_le {d k B i : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ k) (hb : 1 ≤ B) (hi : 1 ≤ i) :
    attenuation d k B i ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hp : 0 ≤ penalty d k := by unfold penalty; positivity
  have h : 0 ≤ 1-1/i + log i / B :=
    add_nonneg (loss_nonneg hi) (div_nonneg (Real.log_nonneg hi) (by linarith))
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h

lemma attenuation_ge {d k B i : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ k) (hb : 1 ≤ B) (hi : 1 ≤ i)
    (hb' : log i ≤ B) : exp (-2 * penalty d k) ≤ attenuation d k B i := by
  apply Real.exp_le_exp.mpr
  have hp : 0 ≤ penalty d k := by unfold penalty; positivity
  have h : 1 - 1/i + log i / B ≤ 2 := by
    have h1 : log i / B ≤ 1 := (div_le_one (by linarith : 0 < B)).mpr hb'
    linarith [show 0 < 1/i by positivity]
  linarith [mul_le_mul_of_nonneg_left h hp]

lemma attenuation_step {d k B i : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ k) (hb : 1 ≤ B) (hi : 0 < i) :
    attenuation d k B (i+1) * (1 + correction d k B (i+1)) ≤ attenuation d k B i := by
  have hB : 0 < B := by linarith
  have hp : 0 ≤ penalty d k := by unfold penalty; positivity
  have hlog : 1/(i+1) ≤ log (i+1) - log i := by
    have h := Real.log_le_sub_one_of_pos (show 0 < i/(i+1) by positivity)
    rw [Real.log_div hi.ne' (by positivity)] at h
    have hg : 1/(i+1) = 1 - i/(i+1) := by field_simp; ring
    linarith
  have hs : 1/(i+1)^2 ≤ 1/i - 1/(i+1) := by
    field_simp
    linarith
  have h : 1/(i+1)^2 + 1/((i+1)*B) ≤
      (1 - 1/(i+1) + log (i+1)/B) - (1 - 1/i + log i/B) := by
    rw [show 1/((i+1)*B) = 1/(i+1)/B by field_simp]
    have hx := div_le_div_of_nonneg_right hlog hB.le
    rw [sub_div] at hx
    linarith
  unfold attenuation
  apply le_trans (mul_le_mul_of_nonneg_left (show 1 + correction d k B (i+1) ≤
      exp (correction d k B (i+1)) by linarith [Real.add_one_le_exp (correction d k B (i+1))])
      (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold correction
  linarith [mul_le_mul_of_nonneg_left h hp]

lemma quadratic_options {d i a F : ℝ} (hd : 0 < d) (hi : d^2 ≤ i)
    (ha : 2*i ≤ d*a) (hf : a^2 ≤ F + a*d) :
    2*d ≤ a ∧ i^2 ≤ d^2*F := by
  have ha' : 2*d ≤ a := (mul_le_mul_iff_right₀ hd).mp (by linarith)
  refine ⟨ha',?_⟩
  have ha0 : 0 ≤ a := by linarith
  have hi0 : 0 ≤ i := le_trans (sq_nonneg d) hi
  have h1 : a^2 ≤ 2*F := by nlinarith
  have h2 : i^2 ≤ (d*a/2)^2 := by gcongr; linarith
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg d),mul_nonneg (sq_nonneg d) (sq_nonneg a)]

lemma correction_main {d k B i F : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hb : 0 < B) (hi : 0 < i) (hF : i^2 ≤ d^2 * F) :
    k^2 + 2*k*d + 4*k*i/B ≤ correction d k B i * F := by
  let C := k^2 + 2*k*d + 4*k
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ C + C*i/B := by
      have h : 4*k ≤ C := by unfold C; nlinarith
      have h' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hi.le) hb.le
      unfold C at *
      linarith
    _ = i^2 * (C*(1/i^2+1/(i*B))) := by field_simp
    _ ≤ (d^2 * F) * (C*(1/i^2+1/(i*B))) :=
      mul_le_mul_of_nonneg_right hF (by positivity)
    _ = _ := by unfold C correction penalty; ring

lemma corrected_gain {d k B i a F T L : ℝ} (hd : 0 < d) (hk : 0 ≤ k)
    (hb : 1 ≤ B) (hi : d^2 ≤ i) (ha : 2*i ≤ d*a) (ha' : a ≤ 2*i)
    (hf : a^2 ≤ F + a*d) (ht : T ≤ F + 2*k*a + k^2) (hi' : 1 < i)
    (hl : F + 2*k*(1-1/B)*(a-d) ≤ L) :
    attenuation d k B i * T ≤ attenuation d k B (i-1) * L := by
  have hb' : 0 < B := by linarith
  have hi0 : 0 < i := lt_of_lt_of_le (by positivity) hi
  obtain ⟨ha2,hF⟩ := quadratic_options hd hi ha hf
  have hl' : F ≤ L := by
    have := loss_nonneg hb
    have had : 0 ≤ a-d := by linarith
    exact le_trans (le_add_of_nonneg_right (by positivity)) hl
  have hF0 : 0 ≤ F := by
    exact (mul_nonneg_iff_of_pos_left (by positivity : 0 < d^2)).mp
      (le_trans (sq_nonneg i) hF)
  have hc : 0 ≤ correction d k B i := by unfold correction penalty; positivity
  have hcl := (correction_main hd.le hk hb' hi0 hF).trans
    (mul_le_mul_of_nonneg_left hl' hc)
  have hterm : 2*k*(a-d)/B ≤ 4*k*i/B := by
    apply div_le_div_of_nonneg_right _ hb'.le
    linarith [mul_le_mul_of_nonneg_left (show a-d ≤ 2*i by linarith) hk]
  have htotal : T ≤ (1 + correction d k B i) * L := by
    simp only [div_eq_mul_inv] at hterm hcl hl
    linarith
  have hstep := attenuation_step hd.le hk hb (show 0 < i-1 by linarith)
  rw [sub_add_cancel] at hstep
  exact le_trans (mul_le_mul_of_nonneg_left htotal (attenuation_pos _ _ _ _).le)
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hstep (hF0.trans hl'))

end LateClique
