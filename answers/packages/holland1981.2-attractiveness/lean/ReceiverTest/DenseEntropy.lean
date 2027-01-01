module

public import ReceiverTest.DenseDefs

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

open Score

/-- A one-point entropy inequality with a quadratic remainder. -/
lemma perturb {p δ q L a : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hm : q ≤ L*p) (ha : |δ| ≤ q*a) (hs : L*a ≤ 1/2) (t : ℝ) :
    (p+δ)*t ≤ p * Real.exp t - p + L*q*a^2 := by
  have ha0 : 0 ≤ a := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans ha) hq
  have hd : 0 < p + δ := by
    have := (abs_le.mp (ha.trans (mul_le_mul_of_nonneg_right hm ha0))).1
    nlinarith [mul_le_mul_of_nonneg_left hs hp.le]
  have u := Real.log_le_sub_one_of_pos (div_pos (mul_pos hp (Real.exp_pos t)) hd)
  rw [Real.log_div (by positivity) hd.ne', Real.log_mul hp.ne' (by positivity), Real.log_exp] at u
  have v := Real.log_le_sub_one_of_pos (div_pos hd hp)
  rw [Real.log_div hd.ne' hp.ne'] at v
  have h₁ := mul_le_mul_of_nonneg_right u hd.le
  have h₂ := mul_le_mul_of_nonneg_right v hd.le
  rw [sub_mul _ 1, div_mul_cancel₀ _ hd.ne'] at h₁
  have h₃ : ((p+δ) / p - 1) * (p+δ) = δ + δ^2/p := by field_simp; ring
  rw [h₃] at h₂
  have h₄ : δ^2/p ≤ L*q*a^2 := by
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ (q*a)^2 := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
      _ = q*(q*a^2) := by ring
      _ ≤ L*p*(q*a^2) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by ring
  linarith

lemma denom_pos {x y b : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < b) :
    0 < denom x y b := by unfold denom; positivity

lemma denom_comm (x y b : ℝ) : denom y x b = denom x y b := by unfold denom; ring

lemma tilt_pos {x : ℝ} (hx : 0 < x) (u : ℝ) : 0 < tilt x u := by unfold tilt; positivity

lemma tilt_add (x u v : ℝ) : tilt x (u+v) = tilt (tilt x u) v := by
  simp [tilt, Real.exp_add, mul_assoc]

private lemma normalizes {x y b : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < b)
    (u v t : ℝ) (w : ℝ)
    (hw : w = Real.log (denom (tilt x u) (tilt y v) (tilt b t)) - Real.log (denom x y b)) :
    1/denom x y b * Real.exp (-w) + x/denom x y b * Real.exp (u-w) +
      y/denom x y b * Real.exp (v-w) + b*x*y/denom x y b * Real.exp (u+v+t-w) =
      1/denom x y b + x/denom x y b + y/denom x y b + b*x*y/denom x y b := by
  let W := denom (tilt x u) (tilt y v) (tilt b t)
  have hW : 0 < W := denom_pos (tilt_pos hx _) (tilt_pos hy _) (tilt_pos hb _)
  have hD := denom_pos hx hy hb
  have he : Real.exp w = W / denom x y b := by
    rw [hw, Real.exp_sub, Real.exp_log hW, Real.exp_log hD]
  rw [Real.exp_neg, Real.exp_sub, Real.exp_sub, Real.exp_sub, he, Real.exp_add, Real.exp_add]
  field_simp
  unfold W denom tilt
  ring

private lemma expand_score (x y b a a' m u v t w : ℝ) :
    (1/denom x y b + (-a-a'+m)) * (-w) + (x/denom x y b + (a-m)) * (u-w) +
      (y/denom x y b + (a'-m)) * (v-w) + (b*x*y/denom x y b + m) * (u+v+t-w) =
    (arcProb x y b + a) * u + (arcProb y x b + a') * v +
      (muProb x y b + m) * t - denom x y b / denom x y b * w := by
  unfold arcProb muProb
  change _ = (x*(1+b*y)/denom x y b + a)*u + (y*(1+b*x)/denom y x b + a')*v + _
      - denom x y b / denom x y b * w
  rw [denom_comm x y b]
  unfold denom
  ring

def loss (L q α β : ℝ) := 3 * (L*q*(2*α+q*β)^2) + L*q^2*β^2

/-- Relative entropy bounds the improvement from any further change of the natural parameters. -/
lemma entropy {x y b a a' m q L α β : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < b)
    (hq : 0 < q)
    (hm : ∀ s : State, (if s = (true,true) then q^2 else q) ≤ L * dyadWeight x y b s.1 s.2)
    (ha : |a| ≤ q*α) (ha' : |a'| ≤ q*α) (hβ : |m| ≤ q^2*β)
    (hs : L*(2*α+q*β) ≤ 1/2) (ht : L*β ≤ 1/2) (u v t : ℝ) :
    (arcProb x y b + a)*u + (arcProb y x b + a')*v + (muProb x y b + m)*t -
      (Real.log (denom (tilt x u) (tilt y v) (tilt b t)) - Real.log (denom x y b)) ≤
      loss L q α β := by
  let w := Real.log (denom (tilt x u) (tilt y v) (tilt b t)) - Real.log (denom x y b)
  have hD := denom_pos hx hy hb
  have h0 := (abs_nonneg _).trans ha
  have haa : |-a-a'+m| ≤ q*(2*α+q*β) := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ha, abs_le.mp ha', abs_le.mp hβ]
  have hab : |a-m| ≤ q*(2*α+q*β) := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ha, abs_le.mp hβ]
  have hac : |a'-m| ≤ q*(2*α+q*β) := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ha', abs_le.mp hβ]
  have h₀ : q ≤ L * (1/denom x y b) := by simpa [dyadWeight, denom] using hm (false,false)
  have h₁ : q ≤ L * (x/denom x y b) := by simpa [dyadWeight, denom] using hm (true,false)
  have h₂ : q ≤ L * (y/denom x y b) := by simpa [dyadWeight, denom] using hm (false,true)
  have h₃ : q^2 ≤ L * (b*x*y/denom x y b) := by simpa [dyadWeight, denom] using hm (true,true)
  have h := expand_score x y b a a' m u v t w
  rw [div_self hD.ne', one_mul] at h
  unfold loss
  rw [← h]
  linarith only [perturb (by positivity) hq h₀ haa hs (-w),
    perturb (by positivity) hq h₁ hab hs (u-w), perturb (by positivity) hq h₂ hac hs (v-w),
    perturb (by positivity) (sq_pos_of_pos hq) h₃ hβ ht (u+v+t-w),
    normalizes hx hy hb u v t w rfl]

end Dense
end ReceiverTest
