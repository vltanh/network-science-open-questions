module

public import ReceiverTest.CellScalar

@[expose] public section

namespace ReceiverTest.Dense.Cell

open Finset Score
open scoped Classical

noncomputable section

structure Dir (u v r : ℝ) : Prop where
  hu : |u| ≤ r
  hv : |v| ≤ r
  hr : r ≤ 1

namespace Dir

variable {u v r : ℝ} (d : Dir u v r)

include d

lemma nonneg : 0 ≤ r := (abs_nonneg _).trans d.hu

lemma left : |u| ≤ 2*r := by linarith [d.hu,d.nonneg]

lemma right : |v| ≤ 2*r := by linarith [d.hv,d.nonneg]

lemma both : |u+v| ≤ 2*r := (abs_add_le _ _).trans (by linarith [d.hu,d.hv])

end Dir

/-- State masses in the order mutual, first arc only, second arc only, empty. -/
structure Mass where
  m : ℝ
  a : ℝ
  b : ℝ
  o : ℝ
  hm : 0 ≤ m
  ha : 0 ≤ a
  hb : 0 ≤ b
  ho : 0 ≤ o
  total : m + a + b + o = 1

namespace Mass

variable (w : Mass) {u v r : ℝ}

def active := w.m + w.a + w.b
def arc := w.m + w.a
def rev := w.m + w.b

def raw (f : ℝ → ℝ) (u v : ℝ) := w.m * f (u+v) + w.a * f u + w.b * f v
def mean (u v : ℝ) := w.raw id u v
def var (u v : ℝ) := w.raw (· ^ 2) u v - w.mean u v ^ 2
def change (u v : ℝ) := w.raw R₁ u v
def Z (u v : ℝ) := 1 + w.change u v

def center (f : ℝ → ℝ) (u v : ℝ) :=
  let t := w.mean u v
  w.m*f (u+v-t) + w.a*f (u-t) + w.b*f (v-t) + w.o*f (-t)

lemma active_nonneg : 0 ≤ w.active := add_nonneg (add_nonneg w.hm w.ha) w.hb

lemma active_le : w.active ≤ 1 := by unfold active;linarith [w.total,w.ho]

lemma arc_nonneg : 0 ≤ w.arc := add_nonneg w.hm w.ha

lemma arc_le : w.arc ≤ w.active := le_add_of_nonneg_right w.hb

lemma raw_bound (d : Dir u v r) {f : ℝ → ℝ} {K : ℝ}
    (h : ∀ z, |z| ≤ 2*r → |f z| ≤ K) : |w.raw f u v| ≤ w.active*K := by
  have h₁ := mul_le_mul_of_nonneg_left (h _ d.both) w.hm
  have h₂ := mul_le_mul_of_nonneg_left (h _ d.left) w.ha
  have h₃ := mul_le_mul_of_nonneg_left (h _ d.right) w.hb
  unfold raw active
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg w.hm,abs_of_nonneg w.ha,abs_of_nonneg w.hb]
  linarith

lemma mean_le (d : Dir u v r) : |w.mean u v| ≤ w.active*(2*r) :=
  w.raw_bound d (fun _ h => h)

lemma mean_small (d : Dir u v r) : |w.mean u v| ≤ 2*r := by
  have hr := d.nonneg
  exact (w.mean_le d).trans (mul_le_of_le_one_left (by positivity) w.active_le)

lemma change_le (d : Dir u v r) : |w.change u v| ≤ w.active*(162*r) :=
  w.raw_bound d (fun _ h => small₁ h d.hr)

lemma change_small (d : Dir u v r) : |w.change u v| ≤ 162*r := by
  have hr := d.nonneg
  exact (w.change_le d).trans (mul_le_of_le_one_left (by positivity) w.active_le)

lemma error_le (d : Dir u v r) :
    |w.change u v - w.mean u v| ≤ w.active*(324*r^2) := by
  have h := w.raw_bound d (f := R₂) (fun _ h => small₂ h d.hr)
  have he : w.change u v - w.mean u v = w.raw R₂ u v := by
    simp only [change,mean,raw,id_eq,R₂]
    ring
  rwa [he]

lemma error_small (d : Dir u v r) : |w.change u v - w.mean u v| ≤ 324*r^2 :=
  (w.error_le d).trans (mul_le_of_le_one_left (by positivity) w.active_le)

lemma Z_formula (u v : ℝ) :
    w.Z u v = w.m * Real.exp (u+v) + w.a * Real.exp u + w.b * Real.exp v + w.o := by
  unfold Z change raw R₁
  linarith [w.total]

lemma Z_lower (d : Dir u v r) : 1/9 ≤ w.Z u v := by
  have h (z) (hz : |z| ≤ 2*r) := exp_lower_two (show |z| ≤ 2 by linarith [d.hr])
  rw [w.Z_formula]
  linarith [w.total,w.ho,mul_le_mul_of_nonneg_left (h _ d.both) w.hm,
    mul_le_mul_of_nonneg_left (h _ d.left) w.ha,mul_le_mul_of_nonneg_left (h _ d.right) w.hb]

lemma Z_pos (d : Dir u v r) : 0 < w.Z u v := lt_of_lt_of_le (by norm_num) (w.Z_lower d)

lemma unscale (d : Dir u v r) {f K : ℝ} (h : |w.Z u v * f| ≤ K) : |f| ≤ 9*K := by
  rw [abs_mul,abs_of_pos (w.Z_pos d)] at h
  linarith [mul_le_mul_of_nonneg_right (w.Z_lower d) (abs_nonneg f)]

lemma mean_formula (u v : ℝ) : w.mean u v = w.arc*u + w.rev*v := by
  simp only [mean,raw,id_eq,arc,rev]
  ring

lemma var_formula (u v : ℝ) :
    w.var u v = w.arc*u^2 + w.rev*v^2 + 2*w.m*u*v - (w.arc*u+w.rev*v)^2 := by
  rw [var,w.mean_formula]
  unfold raw arc rev
  ring

end Mass

end

end ReceiverTest.Dense.Cell
