module

public import Checkerboards.Arithmetic

public section

namespace Checkerboards

open Finset

variable {m n q : ℕ} {G M : Board m n}
  {i j : Fin m} {k : Fin n}

@[simp] theorem mem_common : k ∈ common G i j ↔ G i k = true ∧ G j k = true := by
  simp [common]

theorem common_symm (G : Board m n) (i j : Fin m) : common G i j = common G j i := by
  ext
  simp only [mem_common,and_comm]

theorem diff_card (G M : Board m n) (i j : Fin m) :
    differences G M i j = ((common G i j).filter fun c ↦ M i c ≠ M j c).card := by
  unfold differences forward
  rw [common_symm G j i,card_filter,card_filter,card_filter,←sum_add_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  cases M i c <;> cases M j c <;> decide

theorem diff_le (G M : Board m n) (i j : Fin m) :
    differences G M i j ≤ (common G i j).card := by
  rw [diff_card]
  exact card_filter_le ..

theorem diff_symm (G M : Board m n) (i j : Fin m) :
    differences G M i j = differences G M j i := Nat.add_comm ..

@[simp] theorem forward_self (G M : Board m n) (i : Fin m) : forward G M i i = 0 := by
  simp [forward]

@[simp] theorem diff_self (G M : Board m n) (i : Fin m) :
    differences G M i i = 0 := by simp [differences]

theorem weight_le (G M : Board m n) (h : (common G i j).card ≤ q) :
    weight G M i j ≤ halfProduct q :=
  max_product ((diff_le G M i j).trans h)

theorem twice (f : Fin m → Fin m → ℕ) (self : ∀ i, f i i = 0)
    (symm : ∀ i j, f i j = f j i) :
    2 * pairs f = ∑ i, ∑ j, f i j := by
  unfold pairs
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with ij|rfl|ji
  · simp [ij,not_lt_of_ge ij.le]
  · simp [self]
  simp [ji,not_lt_of_ge ji.le,symm j i]

theorem count_twice (G M : Board m n) :
    2 * count G M = ∑ i, ∑ j, weight G M i j :=
  twice _ (by simp [weight]) (fun _ _ ↦ Nat.mul_comm ..)

theorem cross {P Q : Fin m → Prop} [DecidablePred P] [DecidablePred Q] :
    (∑ i, ∑ j, if P i ∧ Q j then 1 else 0) =
      (univ.filter P).card * (univ.filter Q).card := by
  rw [card_filter,card_filter,sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ ↦ by by_cases a : P i <;> simp [a]

theorem forward_sum (G M : Board m n) :
    (∑ i, ∑ j, forward G M i j) = margin G M := by
  have h : ∀ i j, forward G M i j = ∑ k,
      if (G i k = true ∧ M i k = true) ∧ (G j k = true ∧ M j k = false)
      then 1 else 0 := by
    intro i j
    unfold forward common
    rw [filter_filter,card_filter]
    exact sum_congr rfl fun c _ ↦ by simp [and_assoc,and_left_comm]
  simp_rw [h]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ cross

theorem diff_sum (G M : Board m n) :
    pairs (differences G M) = margin G M := by
  have h := twice (differences G M) (diff_self G M) (diff_symm G M)
  unfold differences at h
  simp only [sum_add_distrib] at h
  have rev : (∑ i, ∑ j, forward G M j i) = margin G M := by rw [sum_comm,forward_sum]
  rw [rev,forward_sum] at h
  unfold differences
  omega

theorem masked (h : ∀ i j, i ≠ j → (common G i j).card ≤ q) :
    4*q*count G M + (q-1)*defect G M q ≤ 4*halfProduct q*margin G M := by
  rw [←diff_sum]
  unfold count defect pairs
  simp only [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  by_cases lt : i < j
  · simp only [ite_eq_left lt]
    exact pair_bound ((diff_le G M i j).trans (h i j lt.ne))
  simp [lt]

theorem margin_bound (t : ℕ) (gc : ∀ k, (univ.filter fun i ↦ G i k = true).card ≤ t) :
    margin G M ≤ n * halfProduct t := by
  have h : ∀ k : Fin n,
      (univ.filter fun i ↦ G i k = true ∧ M i k = true).card *
      (univ.filter fun i ↦ G i k = true ∧ M i k = false).card ≤ halfProduct t := by
    intro k
    apply max_product
    apply le_trans _ (gc k)
    rw [card_filter,card_filter,card_filter,←sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    cases M i k <;> cases G i k <;> decide
  simpa [margin] using sum_le_sum (s:=univ) (fun k _ ↦ h k)

@[simp] theorem common_all (m n : ℕ) (i j : Fin m) :
    common (allCells m n) i j = univ := by ext; simp [allCells]

theorem all_bound (M : Board m n) :
    4*n*count (allCells m n) M + (n-1)*defect (allCells m n) M n ≤
      4*n*(halfProduct m * halfProduct n) := by
  have b := masked (M:=M) (G:=allCells m n) (q:=n) (by simp)
  have margin := margin_bound (M:=M) (G:=allCells m n) m (by simp [allCells])
  exact b.trans ((Nat.mul_le_mul_left _ margin).trans (le_of_eq (by ring)))

theorem rectangle (M : Board m n) :
    count (allCells m n) M ≤ halfProduct m * halfProduct n := by
  by_cases z : n = 0
  · subst n
    simp [count,pairs,weight,forward]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*n by omega)
  exact (Nat.le_add_right ..).trans (all_bound M)

end Checkerboards
