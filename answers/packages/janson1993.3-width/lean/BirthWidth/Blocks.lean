module

public import BirthWidth.Transitions

@[expose] public section
open Finset Filter Function Real Topology Matrix
open scoped Classical
noncomputable section

namespace BirthWidth


lemma block_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < block a n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block]
    unfold rate
    positivity

lemma block_prev (a : ℝ) {n : ℕ} (hn : 0 < n) :
    rate (a+n-1) * block a (n-1) = n * block a n := by
  obtain _|n := n
  · contradiction
  simp only [Nat.succ_sub_one, block, Nat.cast_succ, add_sub_cancel_right,
    add_sub_assoc, add_sub_cancel_right]
  field_simp

lemma lower_sum {ι : Type} [Fintype ι] (d : ι → ℕ) (i : ι) (hi : d i ≠ 0) :
    (∑ j, lower d i j) + 1 = ∑ j, d j := by
  rw [← sum_erase_add univ (lower d i) (mem_univ i), ← sum_erase_add univ d (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, lower d i j = ∑ j ∈ univ.erase i, d j := by
    apply sum_congr rfl
    intro j hj
    simp [lower, ne_of_mem_erase hj]
  rw [he]
  simp only [lower, ite_true]
  omega

lemma lower_prod {ι : Type} [Fintype ι] (a : ι → ℝ) (d : ι → ℕ) (i : ι) (hi : d i ≠ 0) :
    rate (a i + d i - 1) * ∏ j, block (a j) (lower d i j) =
      (d i : ℝ) * ∏ j, block (a j) (d j) := by
  rw [← prod_erase_mul univ (fun j => block (a j) (lower d i j)) (mem_univ i),
    ← prod_erase_mul univ (fun j => block (a j) (d j)) (mem_univ i), mul_left_comm,
    mul_left_comm (d i : ℝ)]
  congr 1
  · apply prod_congr rfl
    intro j hj
    simp [lower, ne_of_mem_erase hj]
  · simpa [lower] using block_prev (a i) (Nat.pos_of_ne_zero hi)

/-- The mass formula satisfies the colored transition recursion. See `lem:recursion`. -/
theorem blockStep {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    mass a 0 = 1 ∧ ∀ d : ι → ℕ, 0 < ∑ i, d i →
      rate ((∑ i, a i) + (∑ i, d i : ℕ) - 1) * mass a d = step a (mass a) d := by
  refine ⟨by simp [mass, block], ?_⟩
  intro d hd
  let n := ∑ i, d i
  let b := ∑ i, a i
  let u := ∏ i, block (a i) (d i)
  have hb : 0 < b := sum_pos (fun i _ => ha i) univ_nonempty
  have hbi := block_pos hb n
  have hbp := block_pos hb (n-1)
  have hstep : step a (mass a) d = n * u / block b (n-1) := by
    unfold step
    calc
      _ = ∑ i, d i * u / block b (n-1) := by
        apply sum_congr rfl
        intro i _
        split
        · rename_i h
          simp [h]
        · rename_i h
          have he : ∑ j, lower d i j = n-1 := by
            have := lower_sum d i h
            unfold n
            omega
          unfold mass
          rw [← mul_div_assoc, lower_prod a d i h, he]
      _ = _ := by rw [← sum_div, ← sum_mul, ← Nat.cast_sum]
  rw [hstep]
  change rate (b+n-1) * (u / block b n) = n * u / block b (n-1)
  field_simp
  linear_combination u * block_prev b hd

/-- Uniqueness under the colored transition recursion. See `prop:block`. -/
theorem blockUnique {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (p : (ι → ℕ) → ℝ) (h0 : p 0 = 1)
    (hp : ∀ d : ι → ℕ, 0 < ∑ i, d i →
      rate ((∑ i, a i) + (∑ i, d i : ℕ) - 1) * p d = step a p d) :
    p = mass a := by
  funext d
  suffices ∀ n, ∀ d, ∑ i, d i = n → p d = mass a d from this _ d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d hn
    by_cases h : (∑ i, d i) = 0
    · have h' : d = 0 := by
        funext i
        exact (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (d i))).mp h i (mem_univ i)
      rw [h', h0, (blockStep a ha).1]
    have hd := Nat.pos_of_ne_zero h
    have hb : 0 < ∑ i, a i := sum_pos (fun i _ => ha i) univ_nonempty
    have hr : 0 < rate ((∑ i, a i) + (∑ i, d i : ℕ) - 1) := by
      have h1 : (1:ℝ) ≤ ((∑ i, d i : ℕ) : ℝ) := by exact_mod_cast hd
      have ht : 0 < (∑ i, a i) + (∑ i, d i : ℕ) - 1 := by linarith
      unfold rate
      positivity
    apply mul_left_cancel₀ hr.ne'
    rw [hp d hd, (blockStep a ha).2 d hd]
    apply sum_congr rfl
    intro i _
    split
    · rfl
    · rename_i hi
      have hh : (∑ j, lower d i j) < n := by
        have := lower_sum d i hi
        omega
      rw [ih _ hh _ rfl]

end BirthWidth
