module

public import CliqueSubdivisions.BareDeriv

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Forest Pivot

variable {n : ℕ} {z y x δ η C : ℝ}

def scale (n : ℕ) (z : ℝ) := Real.sqrt ((n:ℝ)*z^3)
def stepSize (n : ℕ) (z : ℝ) := z / scale n z
def lowerZ (n : ℕ) (z : ℝ) := z - stepSize n z
def upperZ (n : ℕ) (z : ℝ) := z + stepSize n z

structure Band (n : ℕ) (z : ℝ) : Prop where
  two : 2 ≤ n
  pos : 0 < z
  small : 2*z ≤ 1/10000
  large : 2 ≤ scale n z

lemma Band.count (h : Band n z) : 0 < n := lt_of_lt_of_le (by decide) h.two

lemma Band.count' (h : Band n z) : (0:ℝ) < n := Nat.cast_pos.mpr h.count

lemma Band.double (h : Band n z) : Forest.Small (2*z) :=
  ⟨by linarith only [h.pos],h.small⟩

lemma Band.center (h : Band n z) : Forest.Small z :=
  ⟨h.pos,by linarith only [h.small]⟩

lemma Band.scale_pos (h : Band n z) : 0 < scale n z := by linarith only [h.large]

lemma Band.step_pos (h : Band n z) : 0 < stepSize n z := div_pos h.pos h.scale_pos

lemma Band.step_small (h : Band n z) : stepSize n z ≤ z/2 :=
  div_le_div_of_nonneg_left h.pos.le (by norm_num) h.large

lemma Band.step_eq (h : Band n z) : (n:ℝ)*stepSize n z ^ 2 = 1/z := by
  have hn := h.count
  have hz := h.pos
  rw [stepSize,div_pow,scale,Real.sq_sqrt (by positivity)]
  field_simp

lemma Band.step_wide (h : Band n z) : 128 ≤ (n:ℝ)*stepSize n z := by
  have hs : stepSize n z ≤ 1 := by linarith only [h.step_small,h.small]
  have he : 128 ≤ 1/z := (le_div_iff₀ h.pos).mpr (by linarith only [h.small])
  rw [← h.step_eq,sq] at he
  exact he.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h.step_pos.le hs)
    h.count'.le)

lemma Band.lower (h : Band n z) : z/2 ≤ lowerZ n z := by
  unfold lowerZ
  linarith only [h.step_small]

lemma Band.lower_lt (h : Band n z) : lowerZ n z < z := sub_lt_self _ h.step_pos

lemma Band.lower_pos (h : Band n z) : 0 < lowerZ n z := (half_pos h.pos).trans_le h.lower

lemma Band.upper (h : Band n z) : upperZ n z ≤ 2*z := by
  unfold upperZ
  linarith only [h.pos,h.step_small]

lemma Band.lt_upper (h : Band n z) : z < upperZ n z := lt_add_of_pos_right _ h.step_pos

lemma Band.left_small (h : Band n z) : Forest.Small (lowerZ n z) :=
  ⟨h.lower_pos,h.lower_lt.le.trans h.center.small⟩

lemma Band.right_small (h : Band n z) : Forest.Small (upperZ n z) :=
  ⟨h.pos.trans h.lt_upper,h.upper.trans h.small⟩

lemma Band.scale_compare (h : Band n z) (hx : z/2 ≤ x) :
    scale n z ≤ 4 * scale n x := by
  have hz := h.pos
  have hp := (half_pos hz).trans_le hx
  have hs : (n:ℝ)*z^3 ≤ 16*(n*x^3) := by
    have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hz).le hx 3) h.count'.le
    linarith only [hi,show 0 ≤ (n:ℝ)*x^3 by positivity]
  have he := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),
    show Real.sqrt 16 = 4 by rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num)]] at he
  exact he

lemma parameter_le (hx : Forest.Small x) : parameter x ≤ 2 := by
  have h : x^2 ≤ x := by
    rw [sq]
    exact mul_le_of_le_one_right hx.pos.le (by linarith only [hx.small])
  linarith only [parameter_upper hx.pos,hx.small,h]

private lemma prob_gap (hn : 0 < n) (hx : Forest.Small x) :
    parameter x - 4/n ≤ n * probAt n x ∧ n * probAt n x ≤ parameter x := by
  have hn' : (0:ℝ) < n := by positivity
  have hp := parameter_pos hx.pos
  have he : parameter x - n * probAt n x = (parameter x)^2 / (n + parameter x) := by
    rw [prob_at hn hx.pos]
    field_simp
    ring
  have hu : (parameter x)^2 / (n + parameter x) ≤ 4/n :=
    div_le_div₀ (by norm_num)
      ((pow_le_pow_left₀ hp.le (parameter_le hx) 2).trans_eq (by norm_num)) hn' (by linarith only [hp])
  have hl : 0 ≤ (parameter x)^2 / (n + parameter x) := by positivity
  constructor <;> linarith only [he,hu,hl]

lemma prob_two (hn : 0 < n) (hx : Forest.Small x) : (n:ℝ) * probAt n x ≤ 2 :=
  (prob_gap hn hx).2.trans (parameter_le hx)

lemma Band.prob_left (h : Band n z) :
    (n:ℝ)*probAt n (lowerZ n z) ≤ parameter z - stepSize n z/8 := by
  have he := parameter_gap h.lower_pos h.center h.lower_lt
  have hp := (prob_gap h.count h.left_small).2
  unfold lowerZ at *
  linarith only [he,hp,h.step_pos]

lemma Band.prob_right (h : Band n z) :
    parameter z + stepSize n z/8 ≤ (n:ℝ)*probAt n (upperZ n z) := by
  have he := parameter_gap h.pos h.right_small h.lt_upper
  have hp := (prob_gap h.count h.right_small).1
  have hh : 4/(n:ℝ) ≤ stepSize n z/8 := by
    rw [div_le_iff₀ h.count']
    linarith only [h.step_wide]
  unfold upperZ at *
  linarith only [he,hp,hh]

end

end CliqueSubdivisions.Bare
