module

public import CliqueSubdivisions.ArrivalLaw
public import CliqueSubdivisions.InsertionBase

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

variable {m : ℕ} {D : Fin (m+1) → ℕ} {t : Fin (m+1) → ℝ}

/-- Observations in degree order, in increasing time within each degree. -/
structure Schedule (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) : Prop where
  valid : ∀ i, 4 ≤ D i
  order : Monotone D
  positive : ∀ i, 0 < t i
  sorted : ∀ i j, i ≤ j → D i = D j → t i ≤ t j

/-- Mean number of arrivals since the preceding observation of the same degree. -/
def increments (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) (i : Fin (m+1)) :=
  intensity (D i) (t i) -
    if h : i = 0 then 0 else if D (i.pred h).castSucc = D i then
      intensity (D i) (t (i.pred h).castSucc) else 0

/-- Cyclic mass on the scale of the last observation j of its degree. -/
def level (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) (j i : Fin (m+1)) :=
  if D (min i j) = D j then 2*t (min i j) else 0

lemma Schedule.nonneg (h : Schedule D t) (i) : 0 ≤ increments D t i := by
  unfold increments
  have hi := h.positive i
  have he : 0 ≤ intensity (D i) (t i) := by
    unfold intensity
    positivity
  refine sub_nonneg.mpr ?_
  split
  · exact he
  next hn =>
    split
    next hd =>
      unfold intensity
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hp := h.positive (i.pred hn).castSucc
      rw [max_eq_left hp.le, max_eq_left hi.le]
      have ht := h.sorted _ _ (Fin.castSucc_pred_lt hn).le hd
      gcongr
    · exact he

lemma Schedule.rate (h : Schedule D t) {j : Fin (m+1)} (hj : Last D j) (i) :
    insertionRate (D j) i (level D t j) =
      if D i = D j then increments D t i else 0 := by
  have hd : D j ≠ 0 := by have := h.valid j; omega
  have hi := h.positive i
  unfold insertionRate
  by_cases e : D i = D j
  · rw [ite_eq_left e, show level D t j i = 2*t i by simp [level,min_eq_left (hj i e),e]]
    unfold increments intensity
    rw [e,max_eq_left hi.le]
    split
    · simp [zero_pow hd]
    next hn =>
      have hl := (Fin.castSucc_pred_lt hn).le.trans (hj i e)
      have hp := h.positive (i.pred hn).castSucc
      simp only [level,min_eq_left hl,max_eq_left hp.le]
      split
      · ring
      · simp [zero_pow hd]
  rw [ite_eq_right e]
  rcases lt_or_gt_of_ne e with el|eg
  · have hlt := h.order.reflect_lt el
    have hv : level D t j i = 0 := by simp [level, min_eq_left hlt.le, e]
    rw [hv, zero_pow hd]
    split
    · simp [zero_pow hd]
    next hn =>
      have hq := (Fin.castSucc_pred_lt hn).le
      have he := (h.order hq).trans_lt el
      simp [level,min_eq_left (hq.trans hlt.le),he.ne,zero_pow hd]
  have hlt := h.order.reflect_lt eg
  have hn : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) hlt).ne'
  rw [dite_eq_right hn]
  have hle : j ≤ (i.pred hn).castSucc := by
    rw [Fin.le_def, Fin.val_castSucc, Fin.val_pred]
    rw [Fin.lt_def] at hlt
    omega
  simp [level,min_eq_right hlt.le,min_eq_right hle]

lemma Schedule.sum_rate (h : Schedule D t) {j : Fin (m+1)} (hj : Last D j) :
    ∑ i ∈ group D j, increments D t i = intensity (D j) (t j) := by
  have hd : D j ≠ 0 := by have := h.valid j; omega
  rw [group,sum_filter]
  simp_rw [← h.rate hj]
  unfold insertionRate
  simp only [div_eq_mul_inv]
  rw [← sum_mul,sum_sub_distrib,Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun i =>
    (if hn : i = 0 then 0 else level D t j (i.pred hn).castSucc) ^ D j)]
  have he : level D t j (Fin.last m) = 2*t j :=
    by simp [level,min_eq_right (Fin.le_last j)]
  simp [Fin.succ_ne_zero, zero_pow hd,he,intensity,div_eq_mul_inv,max_eq_left (h.positive j).le]

end Arrival
end CliqueSubdivisions
