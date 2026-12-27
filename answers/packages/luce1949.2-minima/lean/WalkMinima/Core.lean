module

public import WalkMinima.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace WalkMinima

variable {V : Type} [Fintype V]

theorem nonneg (G : SimpleGraph V) (n : ℕ) (i j : V) : 0 ≤ walks G n i j := by
  rw [walks, SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  exact Int.natCast_nonneg _

theorem step (G : SimpleGraph V) (n : ℕ) (i j : V) :
    walks G (n + 1) i j = ∑ z, if G.Adj i z then walks G n z j else 0 := by
  simp only [walks, pow_succ', Matrix.mul_apply, SimpleGraph.adjMatrix_apply, ite_mul,
    one_mul, zero_mul]

theorem mono {G U : SimpleGraph V} (h : G ≤ U) (n : ℕ) (i j : V) :
    walks G n i j ≤ walks U n i j := by
  induction n generalizing i with
  | zero => simp [walks]
  | succ n ih =>
    rw [step, step]
    apply sum_le_sum
    intro z _
    by_cases a : G.Adj i z
    · rw [ite_eq_left a, ite_eq_left (h a)]
      exact ih z
    · rw [ite_eq_right a]
      split
      · exact nonneg _ _ _ _
      · exact le_rfl

/-- Joint feasibility under an allowed graph. See `thm:feasible`. -/
theorem feasible (U : SimpleGraph V) (H : ℕ → V → V → ℤ) :
    (∃ G : SimpleGraph V, G ≤ U ∧ ∀ n i j, H n i j ≤ walks G n i j) ↔
      ∀ n i j, H n i j ≤ walks U n i j := by
  exact ⟨fun ⟨_, h, d⟩ n i j => (d n i j).trans (mono h n i j), fun h => ⟨U, le_rfl, h⟩⟩

@[simp]
theorem mem_part (G : SimpleGraph V) (i j : V) : j ∈ part G i ↔ ¬ G.Adj i j := by
  simp [part]

theorem one_le (G : SimpleGraph V) (i : V) : 1 ≤ size G i := by
  have h := card_pos.mpr (show (part G i).Nonempty from ⟨i, by simp⟩)
  unfold size
  omega

theorem part_symm (G : SimpleGraph V) (i j : V) : i ∈ part G j ↔ j ∈ part G i := by
  simp only [mem_part, G.adj_comm j i]

theorem split_step (G : SimpleGraph V) (n : ℕ) (i j : V) :
    walks G (n + 1) i j = (∑ z, walks G n z j) - ∑ z ∈ part G i, walks G n z j := by
  rw [step, part, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  by_cases h : G.Adj i z <;> simp [h]

theorem top_step (n : ℕ) (i j : V) :
    walks ⊤ (n + 1) i j = (∑ z, walks ⊤ n z j) - walks ⊤ n i j := by
  have h : part ⊤ i = {i} := by ext z; simp [SimpleGraph.top_adj, eq_comm]
  rw [split_step, h, sum_singleton]

theorem top_sum (n : ℕ) (j : V) :
    (∑ i, walks ⊤ n i j) = ((Fintype.card V : ℤ) - 1) ^ n := by
  induction n with
  | zero => simp [walks, Matrix.one_apply]
  | succ n ih =>
    simp_rw [top_step]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ih, pow_succ]
    ring

/-- Complete graph capacity, with a diagonal correction. See `thm:capacity`. -/
theorem capacity (n : ℕ) (i j : V) :
    (Fintype.card V : ℤ) * walks ⊤ n i j =
      ((Fintype.card V : ℤ) - 1) ^ n +
        ((if i = j then (Fintype.card V : ℤ) else 0) - 1) * (-1 : ℤ) ^ n := by
  induction n with
  | zero =>
    by_cases h : i = j <;> simp [walks, h]
  | succ n ih =>
    rw [top_step, top_sum, mul_sub, ih, pow_succ, pow_succ]
    ring

theorem size_degree (G : SimpleGraph V) (i : V) :
    size G i = 1 + (Gᶜ.degree i : ℤ) := by
  have h : part G i = insert i (Gᶜ.neighborFinset i) := by
    ext j
    simp only [mem_part, mem_insert, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
    by_cases e : j = i
    · simp [e]
    · simp [e, Ne.symm e]
  rw [size, h, card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]
  omega

/-- Counting forbidden steps by their initial vertices. See `lem:budget`. -/
theorem budget_iff (G : SimpleGraph V) (m : ℕ) :
    Budget G m ↔ total G = Fintype.card V + 2 * (m : ℤ) := by
  have h : total G = (Fintype.card V : ℤ) + 2 * (#Gᶜ.edgeFinset : ℤ) := by
    simp only [total, size_degree, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_one, ← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
    push_cast
    rfl
  unfold Budget
  omega

end WalkMinima
