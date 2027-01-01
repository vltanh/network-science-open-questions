module

public import ReceiverTest.CubicField

@[expose] public section

namespace ReceiverTest.Cubic

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

noncomputable section

variable {E S : Type} [Fintype E] [Fintype S]

namespace Design

variable (D : Design E S)

def response (x : E → S) : E × S → ℝ := D.proj (fun i => D.field x i ^ 2)

def partialResponse (e : E) (x : E → S) : E × S → ℝ := D.proj (fun i => D.rest e x i ^ 2)

def linear (e : E) (x : E → S) : ℝ := D.partialResponse e x (e,x e)

lemma response_bound :
    avg D.w (fun j => avg D.mass (fun x => D.response x j ^ 2)) ≤
      4*D.a*D.trace := by
  rw [avg_comm]
  calc
    _ ≤ avg D.mass (fun x => avg D.w (fun i => D.field x i ^ 4)) := by
      apply avg_mono D.mass_nonneg
      intro x
      have h (z : ℝ) : (z^2)^2 = z^4 := by ring
      exact (D.projection_bound (fun i => D.field x i ^ 2)).trans_eq (avg_congr fun i => h _)
    _ ≤ _ := by
      rw [avg_comm,trace,← avg_left]
      exact avg_mono D.w_nonneg D.field_fourth

/-- Averaging the full squared field at a fresh draw gives the omitted square plus
the variance in the resampled block. Projection acts linearly on this identity. -/
lemma response_split (e : E) (x : E → S) (j : E × S) :
    D.sweep e (fun y => D.response y j) x =
      D.partialResponse e x j + D.proj (D.q e) j := by
  unfold Law.sweep response partialResponse proj
  rw [avg_comm,← avg_add]
  apply avg_congr
  intro i
  rw [avg_right,D.rest_average,add_mul]

lemma partial_bound (e : E) (j : E × S) :
    avg D.mass (fun x => D.partialResponse e x j ^ 2) ≤
      2 * avg D.mass (fun x => D.response x j ^ 2) + 2 * D.proj (D.q e) j ^ 2 := by
  have h (x : E → S) : D.partialResponse e x j ^ 2 ≤
      2 * D.sweep e (fun y => D.response y j ^ 2) x + 2 * D.proj (D.q e) j ^ 2 := by
    rw [eq_sub_of_add_eq (D.response_split e x j).symm]
    exact (sq_diff _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left (avg_sq (D.nonneg e) (D.total e) _) (by norm_num)) le_rfl)
  refine (avg_mono D.mass_nonneg h).trans_eq ?_
  rw [avg_add,avg_left,D.sweep_avg,avg_const D.mass_total]

lemma linear_split (e : E) :
    avg D.mass (fun x => D.linear e x ^ 2) =
      avg (D.p e) (fun s => avg D.mass (fun x => D.partialResponse e x (e,s) ^ 2)) := by
  have h (s : S) : Omits e (fun x => D.partialResponse e x (e,s) ^ 2) := by
    intro x t
    simp only [partialResponse,D.unchanged]
  unfold linear
  rw [D.exchange e (fun x s => D.partialResponse e x (e,s)^2) h,avg_comm]

lemma linear_block (e : E) :
    avg D.mass (fun x => D.linear e x ^ 2) ≤
      2 * avg (D.p e) (fun s => avg D.mass (fun x => D.response x (e,s)^2)) +
      2 * avg D.w (fun i => D.q e i ^ 2) := by
  rw [D.linear_split]
  refine (avg_mono (D.nonneg e) (fun s => D.partial_bound e (e,s))).trans ?_
  rw [avg_add,avg_left,avg_left]
  have h := D.one_block e (g := fun j => D.proj (D.q e) j ^ 2) (fun _ => sq_nonneg _)
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.trans (D.projection_bound _)) (by norm_num))

lemma linear_bound :
    (∑ e, avg D.mass (fun x => D.linear e x ^ 2)) ≤ 10 * D.a * D.trace := by
  refine (sum_le_sum (fun e _ => D.linear_block e)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h := D.response_bound
  rw [D.blocks] at h
  linarith [D.total_q_sq]

end Design

end

end ReceiverTest.Cubic
