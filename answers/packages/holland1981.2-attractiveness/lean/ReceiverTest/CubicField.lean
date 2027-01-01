module

public import ReceiverTest.CubicKernel

@[expose] public section

namespace ReceiverTest.Cubic

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

noncomputable section

variable {E S : Type} [Fintype E] [Fintype S]

namespace Design

variable (D : Design E S)

def field (x : E → S) (i : E × S) : ℝ := part (D.row i) univ x

def rest (e : E) (x : E → S) (i : E × S) : ℝ :=
  part (D.row i) (univ.erase e) x

def cubic (f : E × S → ℝ) : ℝ := avg D.w (fun i => f i ^ 3)

lemma partition (e : E) (x : E → S) (i : E × S) :
    D.field x i = D.rest e x i + D.H i (e,x e) :=
  (sum_erase_add univ (fun d => D.row i d (x d)) (mem_univ e)).symm

lemma unchanged (e : E) (x : E → S) (s : S) :
    D.rest e (Function.update x e s) = D.rest e x := by
  funext i
  exact part_omits (D.row i) (notMem_erase _ _) x s

lemma variance_full (i : E × S) : D.varianceSum (D.row i) univ = D.v i := D.q_sum i

lemma variance_le (i : E × S) (A : Finset E) : D.varianceSum (D.row i) A ≤ D.v i := by
  rw [← D.variance_full]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun e _ _ => D.q_nonneg e i)

lemma moments_row (i : E × S) (A : Finset E) :
    let v := D.varianceSum (D.row i) A
    let f := part (D.row i) A
    avg D.mass f = 0 ∧
    avg D.mass (fun x => f x ^ 2) = v ∧
    |avg D.mass (fun x => f x ^ 3)| ≤ D.a*v ∧
    avg D.mass (fun x => f x ^ 4) ≤ D.a^2*v + 3*v^2 :=
  D.moments (g := D.row i) (D.centered i) (fun e s => D.bound i (e,s)) A

lemma field_sq (i) : avg D.mass (fun x => D.field x i ^ 2) = D.v i :=
  (D.moments_row i univ).2.1.trans (D.variance_full i)

lemma rest_sq (i e) : avg D.mass (fun x => D.rest e x i ^ 2) ≤ D.v i :=
  (D.moments_row i (univ.erase e)).2.1.trans_le (D.variance_le _ _)

lemma field_cube (i) : |avg D.mass (fun x => D.field x i ^ 3)| ≤ D.a * D.v i := by
  rw [← D.variance_full]
  exact (D.moments_row i univ).2.2.1

lemma field_fourth (i) : avg D.mass (fun x => D.field x i ^ 4) ≤ 4 * D.a * D.v i := by
  refine (D.moments_row i univ).2.2.2.trans ?_
  rw [D.variance_full]
  have h₁ := mul_le_mul_of_nonneg_right (D.v_upper i) (D.v_nonneg i)
  have h₂ := mul_le_mul_of_nonneg_right D.small (mul_nonneg D.pos.le (D.v_nonneg i))
  nlinarith

lemma cubic_avg : |avg D.mass (fun x => D.cubic (D.field x))| ≤ D.a*D.trace := by
  unfold cubic trace
  rw [avg_comm,← avg_left]
  exact (avg_abs D.w_nonneg _).trans (avg_mono D.w_nonneg D.field_cube)

lemma cubic_avg_sq : avg D.mass (fun x => D.cubic (D.field x)) ^ 2 ≤ (D.a*D.trace)^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) D.cubic_avg 2

lemma square_row (i) : D.v i ^ 2 ≤ D.a * D.v i := by
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (D.v_upper i) (D.v_nonneg i)

lemma square_trace : avg D.w (fun i => D.v i ^ 2) ≤ D.a*D.trace := by
  rw [trace,← avg_left]
  exact avg_mono D.w_nonneg D.square_row

lemma sum_q_sq (i) : (∑ e, D.q e i ^ 2) ≤ D.a * D.v i := by
  have h : D.a^2 ≤ D.a := by nlinarith [D.pos,D.small]
  calc
    _ ≤ ∑ e, D.a * D.q e i := sum_le_sum fun e _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right ((D.q_upper e i).trans h) (D.q_nonneg _ _)
    _ = _ := by rw [← mul_sum,D.q_sum]

lemma total_q_sq : (∑ e, avg D.w (fun i => D.q e i ^ 2)) ≤ D.a * D.trace := by
  rw [← avg_sum,trace,← avg_left]
  exact avg_mono D.w_nonneg D.sum_q_sq

lemma rest_average (e : E) (x : E → S) (i : E × S) :
    avg (D.p e) (fun s => D.field (Function.update x e s) i ^ 2) =
      D.rest e x i ^ 2 + D.q e i := by
  have h (s : S) : D.field (Function.update x e s) i = D.rest e x i + D.H i (e,s) := by
    rw [D.partition e,D.unchanged,Function.update_self]
  simp only [h]
  exact shift₂ (D.total e) (show avg (D.p e) (D.row i e) = 0 from D.centered i e) _

end Design

end

end ReceiverTest.Cubic
