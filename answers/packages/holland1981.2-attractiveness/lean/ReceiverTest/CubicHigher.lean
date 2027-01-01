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

def second (e : E) (x : E → S) : ℝ :=
  avg D.w (fun i => D.H i (e,x e)^2 * D.rest e x i)

def third (j : E × S) : ℝ := avg D.w (fun i => D.H i j ^ 3)

lemma second_sq (e : E) (x : E → S) :
    D.second e x ^ 2 ≤
      D.a * avg D.w (fun i => D.rest e x i ^ 2 * D.H i (e,x e)^2) := by
  have h := avg_weighted_sq (t := fun i => D.H i (e,x e)^2)
    D.w_nonneg (fun _ => sq_nonneg _) (D.rest e x)
  rw [D.column_norm] at h
  refine h.trans ?_
  have hmod : avg D.w (fun i => D.H i (e,x e)^2 * D.rest e x i ^ 2) =
      avg D.w (fun i => D.rest e x i ^ 2 * D.H i (e,x e)^2) :=
    avg_congr fun i => mul_comm _ _
  rw [hmod]
  exact mul_le_mul_of_nonneg_right (D.v_upper _)
    (avg_nonneg D.w_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))

lemma rest_product (e : E) (i : E × S) :
    avg D.mass (fun x => D.rest e x i ^ 2 * D.H i (e,x e)^2) ≤ D.v i * D.q e i := by
  have h : Omits e (fun x => D.rest e x i ^ 2) := by
    intro x t
    simp only [D.unchanged]
  rw [D.factor h (fun s => D.H i (e,s)^2)]
  exact mul_le_mul_of_nonneg_right (D.rest_sq _ _) (D.q_nonneg _ _)

lemma second_block (e : E) :
    avg D.mass (fun x => D.second e x ^ 2) ≤
      D.a * avg D.w (fun i => D.v i * D.q e i) := by
  refine (avg_mono D.mass_nonneg (D.second_sq e)).trans ?_
  rw [avg_left,avg_comm]
  exact mul_le_mul_of_nonneg_left (avg_mono D.w_nonneg (D.rest_product e)) D.pos.le

lemma second_bound : (∑ e, avg D.mass (fun x => D.second e x ^ 2)) ≤ D.a * D.trace := by
  refine (sum_le_sum (fun e _ => D.second_block e)).trans ?_
  rw [← mul_sum,← avg_sum]
  have h : avg D.w (fun i => ∑ e, D.v i * D.q e i) = avg D.w (fun i => D.v i ^ 2) := by
    apply avg_congr
    intro i
    rw [← mul_sum,D.q_sum,pow_two]
  rw [h]
  have hle : D.a * D.trace ≤ D.trace := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right D.small D.trace_nonneg
  exact mul_le_mul_of_nonneg_left (D.square_trace.trans hle) D.pos.le

lemma third_sq (j : E × S) : D.third j ^ 2 ≤ D.a * D.v j := by
  have h := abs_cube_bound (u := fun i => D.H i j) D.w_nonneg (fun i => D.bound i j)
  rw [D.column_norm] at h
  have hle : |D.third j| ≤ D.v j :=
    h.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right D.small (D.v_nonneg j))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [sq_abs] at hsq
  exact hsq.trans (D.square_row j)

lemma third_bound : (∑ e, avg D.mass (fun x => D.third (e,x e) ^ 2)) ≤ D.a * D.trace := by
  have h := avg_mono D.w_nonneg D.third_sq
  rw [avg_left,D.blocks] at h
  exact (sum_congr rfl (fun e _ => D.marginal e (fun s => D.third (e,s)^2))).trans_le h

end Design

end

end ReceiverTest.Cubic
