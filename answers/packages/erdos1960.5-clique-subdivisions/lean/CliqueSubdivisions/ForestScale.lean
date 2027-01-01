module

public import CliqueSubdivisions.ForestTilt

/-! The central saddle estimate in terms of deviations of the edge
count and surplus from their deterministic means. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Simplicity

variable {n m : ℕ} {w z x h : ℝ}

/-- Center of the internal edge count. -/
def meanEdges (n : ℕ) (z : ℝ) := meanSize n z + meanSurplus n z / 2

/-- Absolute deviation of the edge count in units of the square root of n z. -/
def deviation (n m : ℕ) (z : ℝ) := |m-meanEdges n z| / √(n*z)

def radius (w : ℝ) (m : ℕ) := √(2*m*w)

lemma radius_sq (hw : 0 < w) (m : ℕ) : radius w m ^ 2 = 2*m*w :=
  sq_sqrt (by positivity)

lemma mean_edges_eq (hz : Small z) (hc : parameter z = n*w) :
    2*w * meanEdges n z = z^2 := by
  have he := parameter_eq hz.pos
  rw [hc] at he
  unfold meanEdges meanSize meanSurplus
  linear_combination -z*he

lemma mean_excess_eq (hc : parameter z = n*w) :
    w * meanSurplus n z = parameter z * exp (-z)*gradient z := by
  unfold meanSurplus gradient expo
  rw [← mul_assoc,mul_comm w,← hc]
  have he : exp (-z)*exp z = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  linear_combination -parameter z*(z-2)*he

lemma distance (hz : Small z) (hw : 0 < w) (hc : parameter z = n*w)
    (hx : Central z x) (hxx : x^2 = 2*m*w) :
    (deviation n m z)^2 ≤ 4*z*(x-z)^2/w := by
  have hp : 1 ≤ n*w := by rw [← hc];exact hz.one
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hp) hw.le
  have hz' := hz.pos
  have hl : (x+z)^2 ≤ (4*z)^2 :=
    pow_le_pow_left₀ (by linarith only [hx.1,hz.pos]) (by linarith only [hx.2,hz.pos]) _
  have he : 2*w*(m-meanEdges n z) = (x-z)*(x+z) := by
    linarith only [mean_edges_eq hz hc,hxx]
  rw [deviation,div_pow,sq_abs,sq_sqrt (by positivity)]
  field_simp
  apply le_of_mul_le_mul_left _ hw
  have h' := mul_le_mul_of_nonneg_left hl (sq_nonneg (x-z))
  have h'' := mul_le_mul_of_nonneg_right hp (show 0 ≤ z^2*(x-z)^2 by positivity)
  linarith only [congrArg (·^2) he,h',h'']

lemma cost_center (hz : Small z) (hw : 0 < w) (hc : parameter z = n*w)
    (hx : Central z x) (hxx : x^2 = 2*m*w) (hh : |h| ≤ 1)
    (hsmall : n*z^3*h^2 ≤ 1) :
    action (parameter z) x (rootMean z x) h / w - h*meanSurplus n z ≤
      108192 - 2*deviation n m z := by
  have hp : 1 ≤ n*w := by rw [← hc];exact hz.one
  have he : z^3*h^2 ≤ w := by
    have hl := mul_le_mul_of_nonneg_left hsmall hw.le
    have hu := mul_le_mul_of_nonneg_right hp (mul_nonneg (pow_nonneg hz.pos.le 3) (sq_nonneg h))
    linarith only [hl,hu]
  have ha := centered_action hz hx hh
  rw [← mean_excess_eq hc] at ha
  have hd := (le_div_iff₀ hw).mp (distance hz hw hc hx hxx)
  have hs := mul_nonneg hw.le (sq_nonneg (deviation n m z-8192))
  rw [sub_le_iff_le_add,div_le_iff₀ hw]
  linarith only [ha,hd,hs,he]

def momentCap := 2415919104 * exp 108195

lemma cap_pos : 0 < momentCap := by unfold momentCap; positivity

lemma central_estimate (hz : Small z) (hn : 0 < n) (hw : 0 < w)
    (hc : parameter z = n*w) (hg : 1 ≤ n*z^3)
    (hx : Central z (radius w m)) (hh : |h| ≤ 1) (hsmall : n*z^3*h^2 ≤ 1) :
    strip n m w h * exp (deviation n m z - h*meanSurplus n z) ≤
      momentCap / √(n*z) * exp (-deviation n m z) := by
  let x := radius w m
  let y := rootMean z x
  have hu := root_near hz hx.2
  have hb := strip_local hn hz.pos hg hw hc hz.two hx.1 (radius_sq hw m)
    (y := y) (by unfold y x;linarith only [hu,hz.small]) (root_upper hz (central_lower hz hx)) hu h
  have hd := cost_center hz hw hc hx (radius_sq hw m) hh hsmall
  refine (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,momentCap]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  rw [mul_assoc 2415919104,mul_assoc 2415919104,mul_assoc 2415919104,
    ← exp_add,← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by unfold y x; linarith only [hd])) (by norm_num)

lemma remote_estimate (hz : Small z) (hn : 0 < n) (hw : 0 < w)
    (hc : parameter z = n*w) (hx : ¬ Central z (radius w m)) :
    strip n m w 0 ≤ 18*exp 3*√n * exp (-(n*z^3/32768)) := by
  obtain ⟨y,hy,hy',ha⟩ := remote_saddle hz (sqrt_nonneg _) hx
  refine (strip_crude hw (sqrt_nonneg _) (radius_sq hw m) hy hy' hn hc hz.two).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp,div_le_iff₀ hw]
  have hl := mul_le_mul_of_nonneg_right hz.two (pow_nonneg hz.pos.le 3)
  rw [hc] at hl
  linarith only [ha,hl]

end

end CliqueSubdivisions.Forest
