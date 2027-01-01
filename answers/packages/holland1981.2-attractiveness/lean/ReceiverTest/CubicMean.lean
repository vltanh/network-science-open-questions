module

public import ReceiverTest.Defs

@[expose] public section

namespace ReceiverTest.Cubic

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

/-- A weighted sum. The weights need not be normalized. -/
def avg (w f : I → ℝ) : ℝ := ∑ i, w i * f i

lemma avg_congr {w f g : I → ℝ} (h : ∀ i, f i = g i) : avg w f = avg w g :=
  congrArg (avg w) (funext h)

lemma avg_mono {w f g : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

lemma avg_nonneg {w f : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, 0 ≤ f i) :
    0 ≤ avg w f :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (h i)

lemma avg_const {w : I → ℝ} (hn : ∑ i, w i = 1) (a : ℝ) :
    avg w (fun _ => a) = a := by rw [avg,← sum_mul,hn,one_mul]

lemma avg_add (w f g : I → ℝ) :
    avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp only [avg,mul_add,sum_add_distrib]

lemma avg_sub (w f g : I → ℝ) :
    avg w (fun i => f i - g i) = avg w f - avg w g := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma avg_left (w : I → ℝ) (a : ℝ) (f : I → ℝ) :
    avg w (fun i => a * f i) = a * avg w f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_right (w : I → ℝ) (a : ℝ) (f : I → ℝ) :
    avg w (fun i => f i * a) = avg w f * a := by
  simp only [avg,sum_mul,mul_assoc]

lemma avg_comm (w : I → ℝ) (v : J → ℝ) (f : I → J → ℝ) :
    avg w (fun i => avg v (fun j => f i j)) = avg v (fun j => avg w (fun i => f i j)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype J] in
lemma avg_sum (w : I → ℝ) (s : Finset J) (f : I → J → ℝ) :
    avg w (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, avg w (fun i => f i j) := by
  simp only [avg,mul_sum]
  exact sum_comm

lemma avg_abs {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (f : I → ℝ) :
    |avg w f| ≤ avg w (fun i => |f i|) := by
  unfold avg
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => by
    rw [abs_mul,abs_of_nonneg (hw i)])

lemma avg_sq {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (f : I → ℝ) :
    (avg w f)^2 ≤ avg w (fun i => f i ^ 2) := by
  let u := avg w f
  have h := avg_mono hw (f := fun i => 2*u*f i - u^2) (g := fun i => f i ^ 2)
    (fun i => by nlinarith [sq_nonneg (u-f i)])
  rw [avg_sub,avg_left,avg_const hn] at h
  unfold u at h
  nlinarith

lemma avg_weighted_sq {w t : I → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i)
    (f : I → ℝ) : (avg w (fun i => t i * f i))^2 ≤
      avg w t * avg w (fun i => t i * f i^2) := by
  let r := fun i => Real.sqrt (w i * t i)
  have hr (i) : (r i)^2 = w i * t i := Real.sq_sqrt (mul_nonneg (hw i) (ht i))
  have h := sum_mul_sq_le_sq_mul_sq univ r (fun i => r i * f i)
  simpa only [← mul_assoc,← sq,mul_pow,hr,avg] using h

lemma sq_three (A B C : ℝ) :
    (3*A + 3*B + C)^2 ≤ 27*A^2 + 27*B^2 + 3*C^2 := by
  nlinarith [sq_nonneg (3*A-3*B),sq_nonneg (3*A-C),sq_nonneg (3*B-C)]

lemma sq_diff (A B : ℝ) : (A-B)^2 ≤ 2*A^2 + 2*B^2 := by
  nlinarith [sq_nonneg (A+B)]

end

end ReceiverTest.Cubic
