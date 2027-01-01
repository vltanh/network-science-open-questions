module

public import CliqueSubdivisions.HistogramProduct

@[expose] public section

namespace CliqueSubdivisions.Histogram

open Finset
open scoped BigOperators Classical

noncomputable section

variable {s m : ℕ}

def counts (x : Fin s → Fin m) (i : Fin m) := (univ.filter fun j => x j = i).card

lemma counts_sum (x : Fin s → Fin m) : ∑ i, counts x i = s := by
  simp only [counts, card_filter]
  rw [sum_comm]
  simp

lemma counts_surplus (x : Fin s → Fin m) : ∑ i, i.val * counts x i = ∑ j, (x j).val := by
  simp only [counts, card_filter, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  simp

/-- Total weight of labelled outcomes having the given multiplicities. -/
def classMass (s : ℕ) (w : Fin m → ℝ) (k : Fin m → ℕ) :=
  ∑ x : Fin s → Fin m, if counts x = k then ∏ i, w (x i) else 0

private def reduce (k : Fin m → ℕ) (i j : Fin m) := if i = j then k j - 1 else k j

private lemma reduce_sum {k : Fin m → ℕ} {i : Fin m} (hi : 0 < k i)
    (hk : ∑ j, k j = s+1) : ∑ j, reduce k i j = s := by
  have hr : ∑ j ∈ univ.erase i, reduce k i j = ∑ j ∈ univ.erase i, k j :=
    sum_congr rfl fun j h => ite_eq_right (Ne.symm (mem_erase.mp h).1)
  rw [← sum_erase_add _ k (mem_univ i)] at hk
  rw [← sum_erase_add _ _ (mem_univ i), hr, reduce, ite_eq_left rfl]
  omega

private lemma counts_cons (i : Fin m) (x : Fin s → Fin m) (k : Fin m → ℕ) :
    counts (s := s+1) (Fin.cons i x) = k ↔ 0 < k i ∧ counts x = reduce k i := by
  have h (j : Fin m) : counts (s := s+1) (Fin.cons i x) j =
      (if i = j then 1 else 0) + counts x j := by
    rw [counts, card_filter, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, counts, card_filter]
  constructor
  · intro he
    have hh := h i
    rw [he, ite_eq_left rfl] at hh
    refine ⟨by omega, ?_⟩
    funext j
    have hj := h j
    rw [he] at hj
    unfold reduce
    split <;> rename_i ht <;> simp [ht] at hj <;> omega
  · rintro ⟨hi,he⟩
    funext j
    rw [h, he, reduce]
    split
    · rename_i hj; subst j; omega
    · omega

private lemma class_step (s : ℕ) (w : Fin m → ℝ) (k : Fin m → ℕ) :
    classMass (s+1) w k =
      ∑ i, if 0 < k i then w i * classMass s w (reduce k i) else 0 := by
  unfold classMass
  rw [← (Fin.consEquiv (fun _ : Fin (s+1) => Fin m)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  by_cases hi : 0 < k i
  · rw [ite_eq_left hi, mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [Fin.consEquiv_apply, counts_cons, hi, true_and, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, mul_ite, mul_zero]
  simp only [Fin.consEquiv_apply, counts_cons, hi, false_and, ite_false, sum_const_zero]

private lemma prod_reduce (w : Fin m → ℝ) (k : Fin m → ℕ) {i : Fin m} (hi : 0 < k i) :
    w i * (∏ j, w j ^ reduce k i j / (reduce k i j).factorial) =
      k i * (∏ j, w j ^ k j / (k j).factorial) := by
  have hr : (∏ j ∈ univ.erase i, w j ^ reduce k i j / (reduce k i j).factorial) =
      ∏ j ∈ univ.erase i, w j ^ k j / (k j).factorial := by
    apply prod_congr rfl
    intro j hj
    rw [reduce, ite_eq_right (Ne.symm (mem_erase.mp hj).1)]
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _
    (fun j => w j ^ k j / (k j).factorial) (mem_univ i), hr, reduce, ite_eq_left rfl,
    ← mul_assoc, ← mul_assoc]
  congr 1
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [hl, Nat.succ_sub_one, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

lemma class_formula (s : ℕ) (w : Fin m → ℝ) (k : Fin m → ℕ) (hk : ∑ i, k i = s) :
    classMass s w k = (s.factorial:ℝ) * ∏ i, w i ^ k i / (k i).factorial := by
  induction s generalizing k with
  | zero =>
    have h₀ : k = 0 := funext fun i =>
      (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (k j))).mp hk i (mem_univ _)
    have hc (x : Fin 0 → Fin m) : counts x = 0 := by funext i; simp [counts]
    simp [classMass, h₀, hc]
  | succ s ih =>
    rw [class_step]
    calc
      _ = ∑ i, k i * ((s.factorial:ℝ) * ∏ j, w j ^ k j / (k j).factorial) := by
        apply sum_congr rfl
        intro i _
        split
        · rename_i hi
          rw [ih _ (reduce_sum hi hk), mul_left_comm, prod_reduce w k hi]
          ring
        · rename_i hi
          simp [show k i = 0 by omega]
      _ = _ := by
        rw [← sum_mul, ← Nat.cast_sum, hk, Nat.factorial_succ, Nat.cast_mul, mul_assoc]

lemma class_product (s : ℕ) (w : Fin m → ℝ) (k : Fin m → ℕ) (hk : ∑ i, k i = s) :
    Real.exp (-(∑ i, w i)) * classMass s w k = s.factorial * poissonVector w k := by
  rw [class_formula _ _ _ hk, poissonVector]
  simp only [poissonAtom, mul_div_assoc, prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib]
  ring

end

end CliqueSubdivisions.Histogram
