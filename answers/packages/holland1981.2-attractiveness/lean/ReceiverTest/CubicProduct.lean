module

public import ReceiverTest.CubicLinear
public import ReceiverTest.CubicHigher

@[expose] public section

namespace ReceiverTest.Cubic

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

noncomputable section

variable {E S : Type} [Fintype E] [Fintype S]

namespace Design

variable (D : Design E S)

def value (x : E → S) := D.cubic (D.field x)

def center (e : E) (x : E → S) := D.cubic (D.rest e x)

lemma center_omits (e : E) : Omits e (D.center e) := by
  intro x s
  rw [center,D.unchanged,center]

lemma increment (e : E) (x : E → S) :
    D.value x - D.center e x =
      3 * D.linear e x + 3 * D.second e x + D.third (e,x e) := by
  unfold value center cubic linear partialResponse proj second third
  rw [← avg_sub,← avg_left,← avg_left,← avg_add,← avg_add]
  apply avg_congr
  intro i
  rw [D.partition e]
  ring

lemma increment_avg (e : E) :
    avg D.mass (fun x => (D.value x - D.center e x)^2) ≤
      27 * avg D.mass (fun x => D.linear e x ^ 2) +
      27 * avg D.mass (fun x => D.second e x ^ 2) +
      3 * avg D.mass (fun x => D.third (e,x e)^2) := by
  rw [← avg_left,← avg_left,← avg_left,← avg_add,← avg_add]
  apply avg_mono D.mass_nonneg
  intro x
  rw [D.increment]
  exact sq_three _ _ _

lemma total_increment :
    (∑ e, avg D.mass (fun x => (D.value x - D.center e x)^2)) ≤
      300 * (D.a * D.trace) := by
  refine (sum_le_sum (fun e _ => D.increment_avg e)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  linarith [D.linear_bound,D.second_bound,D.third_bound]

lemma product_bound :
    avg D.mass (fun x => D.value x ^ 2) ≤ 300 * (D.a * D.trace) + (D.a * D.trace)^2 := by
  rw [add_comm]
  exact (D.efron_stein D.value D.center D.center_omits).trans
    (add_le_add D.cubic_avg_sq D.total_increment)

end Design

end

end ReceiverTest.Cubic
