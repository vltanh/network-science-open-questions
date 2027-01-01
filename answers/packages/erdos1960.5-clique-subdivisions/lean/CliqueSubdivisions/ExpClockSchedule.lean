module

public import CliqueSubdivisions.ExpClockTransition

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Arrival.Exponential

open MeasureTheory ProbabilityTheory

variable {m : ℕ} {D : Fin (m+1) → ℕ} {a t : Fin (m+1) → ℝ}

def before (m k : ℕ) := univ.filter fun i : Fin (m+1) => i.val < k

def partialSum {A : Type} [AddCommMonoid A] (D : Fin (m+1) → ℕ) (v : Fin (m+1) → A)
    (d k : ℕ) := ∑ i ∈ before m k, if D i = d then v i else 0

lemma before_step (i : Fin (m+1)) :
    before m (i.val+1) = insert i (before m i.val) := by
  ext j
  simp [before,Fin.ext_iff]
  omega

lemma before_zero (m : ℕ) : before m 0 = ∅ := by simp [before]

lemma before_end (m : ℕ) : before m (m+1) = univ := by
  exact filter_true_of_mem fun i _ => i.isLt

lemma self_not_before (i : Fin (m+1)) : i ∉ before m i.val := by simp [before]

lemma partial_zero {A : Type} [AddCommMonoid A] (D : Fin (m+1) → ℕ) (v : Fin (m+1) → A)
    (d : ℕ) : partialSum D v d 0 = 0 := by simp [partialSum,before_zero]

lemma partial_step {A : Type} [AddCommMonoid A] (D : Fin (m+1) → ℕ) (v : Fin (m+1) → A)
    (i : Fin (m+1)) :
    partialSum D v (D i) (i.val+1) = partialSum D v (D i) i.val + v i := by
  rw [partialSum,before_step,sum_insert (self_not_before i)]
  simp [partialSum,add_comm]

lemma partial_other {A : Type} [AddCommMonoid A] (v : Fin (m+1) → A)
    {i : Fin (m+1)} {e : ℕ} (he : e ≠ D i) :
    partialSum D v e (i.val+1) = partialSum D v e i.val := by
  rw [partialSum,before_step,sum_insert (self_not_before i),ite_eq_right (Ne.symm he),zero_add]
  rfl

lemma partial_count (D z : Fin (m+1) → ℕ) (i : Fin (m+1)) :
    partialSum D z (D i) (i.val+1) = cumulative D z i := by
  rw [partialSum,before,sum_filter,cumulative]
  apply sum_congr rfl
  intro j _
  by_cases he : D j = D i
  · simp [he,jumpAt]
  · simp [he,jumpAt]

lemma partial_time (h : Schedule D t) (i : Fin (m+1)) :
    partialSum D (increments D t) (D i) (i.val+1) = intensity (D i) (t i) := by
  induction i using Fin.induction with
  | zero => rw [partial_step]; simp [partial_zero,increments]
  | succ i ih =>
    rw [partial_step]
    have hi : i.succ ≠ 0 := i.succ_ne_zero
    have he : increments D t i.succ = intensity (D i.succ) (t i.succ) -
        (if D i.castSucc = D i.succ then intensity (D i.succ) (t i.castSucc) else 0) := by
      simp [increments,hi]
    rw [he]
    by_cases hd : D i.castSucc = D i.succ
    · rw [ite_eq_left hd]
      rw [hd] at ih
      exact (congrArg (· + _) ih).trans (add_sub_cancel _ _)
    have hz : partialSum D (increments D t) (D i.succ) i.succ.val = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj' : j ≤ i.castSucc := Nat.lt_succ_iff.mp (mem_filter.mp hj).2
      have hlt : D i.castSucc < D i.succ := lt_of_le_of_ne (h.order Fin.castSucc_lt_succ.le) hd
      exact ite_eq_right ((h.order hj').trans_lt hlt).ne
    rw [ite_eq_right hd,hz,zero_add,sub_zero]

lemma cumulative_inj (D : Fin (m+1) → ℕ) : Function.Injective (cumulative D) := by
  intro u v he
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hh := congrFun he i
    rw [←partial_count,←partial_count,partial_step,partial_step] at hh
    have hs : partialSum D u (D i) i.val = partialSum D v (D i) i.val := by
      apply sum_congr rfl
      intro j hj
      rw [ih j (mem_filter.mp hj).2]
    rw [hs] at hh
    exact Nat.add_left_cancel hh

end CliqueSubdivisions.Arrival.Exponential
