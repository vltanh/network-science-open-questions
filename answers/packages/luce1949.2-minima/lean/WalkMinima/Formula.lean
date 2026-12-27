module

public import WalkMinima.Pairing

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace WalkMinima

variable {V : Type} [Fintype V]

theorem part_const {G : SimpleGraph V} (p : Paired G) (i : V) (f : ℤ → ℤ) :
    (∑ z ∈ part G i, f (size G z)) = size G i * f (size G i) := by
  calc
    _ = ∑ _ ∈ part G i, f (size G i) := by
      apply sum_congr rfl
      intro z hz
      simp only [size, same_part p hz]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl

theorem row_const {G : SimpleGraph V} (p : Paired G) {i z : V} (h : z ∈ part G i)
    (n : ℕ) (j : V) : walks G (n + 1) z j = walks G (n + 1) i j := by
  rw [split_step, split_step, same_part p h]

theorem pair_step {G : SimpleGraph V} (p : Paired G) (t : ℕ) (i j : V) :
    walks G (t + 2) i j = (∑ z, walks G (t + 1) z j) - size G i * walks G (t + 1) i j := by
  rw [split_step]
  congr 1
  calc
    _ = ∑ _ ∈ part G i, walks G (t + 1) i j := by
      exact sum_congr rfl (fun z hz => row_const p hz t j)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl

theorem correction {G : SimpleGraph V} (p : Paired G) (j : V) (f : ℤ → ℤ) :
    (∑ z, if G.Adj z j then 0 else f (size G z)) = size G j * f (size G j) := by
  rw [← part_const p, part, sum_filter]
  apply sum_congr rfl
  intro z _
  rw [G.adj_comm z j, ite_not]

/-- Exact power of a complete graph with a matching removed. See `lem:formula`. -/
theorem paired_walks (G : SimpleGraph V) {m : ℕ} (b : Budget G m) (p : Paired G)
    (t : ℕ) (i j : V) :
    walks G (t + 1) i j = base (Fintype.card V) (2 * m) (t + 1) (size G i) (size G j) +
      if G.Adj i j then 0 else (-1 : ℤ) ^ (t + 1) * size G i ^ t := by
  induction t generalizing i with
  | zero =>
    simp only [walks, zero_add, pow_one, SimpleGraph.adjMatrix_apply, base, pow_zero]
    split <;> ring
  | succ t ih =>
    have num := (count_ends p m).mp b
    have s := sum_sizes p (fun a => base (Fintype.card V) (2 * m) (t + 1) a (size G j))
    rw [num] at s
    push_cast at s
    have c := correction p j (fun a => (-1 : ℤ) ^ (t + 1) * a ^ t)
    rw [pair_step p]
    simp_rw [ih]
    rw [sum_add_distrib, s, c]
    conv_rhs => lhs; rw [base]
    by_cases h : G.Adj i j
    · rw [ite_eq_left h, ite_eq_left h, pow_succ (size G j)]
      ring
    · rw [ite_eq_right h, ite_eq_right h, pow_succ (size G j), pow_succ (size G i),
        pow_succ (-1 : ℤ) (t + 1)]
      ring

theorem absent {G : SimpleGraph V} {m n : ℕ} (b : Budget G m) (p : Paired G)
    (odd : Odd n) {i j : V} (ne : i ≠ j) (h : ¬ G.Adj i j) :
    walks G n i j = floorCount (Fintype.card V) m n := by
  have si := (p i).antisymm (size_two ne h)
  have sj := (p j).antisymm (size_two ne.symm (fun a => h a.symm))
  cases n with
  | zero => exact (Nat.not_odd_zero odd).elim
  | succ t =>
    rw [paired_walks G b p, si, sj, ite_eq_right h, odd.neg_one_pow, floorCount, gap,
      Nat.add_sub_cancel]
    ring

theorem distinct {G : SimpleGraph V} {m n : ℕ} (b : Budget G m) (p : Paired G)
    (odd : Odd n) {i j : V} (a : G.Adj i j) (s : size G i + size G j = 4) :
    walks G n i j = floorCount (Fintype.card V) m n + gap n := by
  have hi := p i
  have hj := p j
  cases n with
  | zero => exact (Nat.not_odd_zero odd).elim
  | succ t =>
    rw [paired_walks G b p, show size G i = 2 by omega, show size G j = 2 by omega,
      ite_eq_left a, add_zero, floorCount, sub_add_cancel]

end WalkMinima
