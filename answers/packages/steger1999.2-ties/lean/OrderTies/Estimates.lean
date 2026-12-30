module

public import OrderTies.Words

@[expose] public section
open Finset Filter
open scoped Classical
noncomputable section

namespace OrderTies

/-- Follow the outgoing edges until the remaining charge is at most b. See `lem:dyadic`. -/
theorem dyadicLoss {I : Type} [Fintype I] (c k f : I → ℕ) (b : ℕ)
    (h : ∀ i, c i ≤ k i)
    (forward : ∀ i, b < c i → ∃ j, f i < f j ∧ c i ≤ k j)
    (r : I) : k r + ∑ i, c i ≤ (∑ i, k i) + b := by
  classical
  have claim (S : Finset I) (i : I) (hi : i ∈ S) (reach : ∀ j, f i < f j → j ∈ S) :
      k i ≤ (∑ v ∈ S, (k v - c v)) + b := by
    induction S using Finset.strongInductionOn generalizing i
    rename_i S ih
    rw [← add_sum_erase S _ hi]
    by_cases pos : b < c i
    · obtain ⟨j, hj, hc⟩ := forward i pos
      have neq : j ≠ i := fun eq => (ne_of_lt hj) (congrArg f eq.symm)
      have aux := ih (S.erase i) (erase_ssubset hi) j
        (mem_erase.mpr ⟨neq,reach j hj⟩) (by
          intro x hx
          have lt := lt_trans hj hx
          exact mem_erase.mpr ⟨fun eq => (ne_of_lt lt) (congrArg f eq.symm),reach x lt⟩)
      omega
    · omega
  have bound := claim univ r (mem_univ r) (fun j _ => mem_univ j)
  apply le_trans (Nat.add_le_add_right bound (∑ i, c i))
  rw [add_right_comm, ← sum_add_distrib]
  exact Nat.add_le_add_right (sum_le_sum fun i _ => (Nat.sub_add_cancel (h i)).le) _

/-- Cancel matched words in a pair of finite truncations. See `lem:cancel`. -/
theorem switchGap {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) (u : X → ℝ) (v : Y → ℝ) (f : X → Y) (g : Y → X)
    (forward : ∀ x ∈ A, f x ∈ B) (back : ∀ y ∈ B, g y ∈ A)
    (left : ∀ x ∈ A, g (f x) = x) (right : ∀ y ∈ B, f (g y) = y)
    (same : ∀ x ∈ A, u x = v (f x)) (low high : ℝ)
    (hl : low ≤ ∑ x ∈ Aᶜ, u x) (hh : ∑ y ∈ Bᶜ, v y ≤ high) :
    low - high ≤ (∑ x, u x) - ∑ y, v y := by
  have paired : ∑ x ∈ A, u x = ∑ y ∈ B, v y :=
    sum_bij' (fun x _ => f x) (fun y _ => g y) forward back left right same
  rw [← sum_add_sum_compl A u, ← sum_add_sum_compl B v, paired, add_sub_add_left_eq_sub]
  exact sub_le_sub hl hh

/-- Extend a partial coupling by distributing its deficit over the unused margins. See `lem:fill`. -/
theorem completeCoupling {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (a : I → J → ℝ) (d : ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1)
    (row : ∀ i, ∑ j, a i j ≤ p i) (col : ∀ j, ∑ i, a i j ≤ q j)
    (hd : 0 < d) (mass : ∑ i, ∑ j, a i j = 1 - d) :
    (∀ i j, a i j ≤ fill p q a d i j) ∧
    (∀ i, ∑ j, fill p q a d i j = p i) ∧ (∀ j, ∑ i, fill p q a d i j = q j) := by
  have dm : ∑ j, (q j - ∑ i, a i j) = d := by
    rw [sum_sub_distrib, hq, sum_comm, mass]
    ring
  have dn : ∑ i, (p i - ∑ j, a i j) = d := by
    rw [sum_sub_distrib, hp, mass]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (sub_nonneg.mpr (row i)) (sub_nonneg.mpr (col j))) hd.le)
  · intro i
    simp only [fill, div_eq_mul_inv, sum_add_distrib, ← sum_mul, ← mul_sum, dm]
    rw [mul_assoc, mul_inv_cancel₀ hd.ne', mul_one, add_sub_cancel]
  · intro j
    simp only [fill, div_eq_mul_inv, sum_add_distrib, ← sum_mul, dn]
    rw [mul_comm d, mul_assoc, mul_inv_cancel₀ hd.ne', mul_one, add_sub_cancel]

end OrderTies
