module

public import BalancedExchange.Defs

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {w : V → V → ℝ} {a : V → ℝ} {c : Finset V → ℝ}
  {L : Finset (Finset V)} {n : ℕ}

omit [DecidableEq V] [Fintype B] in
theorem in_block {u : V} {i : B} : u ∈ block p i ↔ p u = i := by simp [block]

omit [DecidableEq V] in
theorem reindex (p : V → B) (f : V → ℝ) :
    ∑ i, ∑ u ∈ block p i, f u = ∑ u, f u := by
  simp only [block, sum_filter]
  rw [sum_comm]
  simp

omit [DecidableEq V] in
theorem internal (p : V → B) (w : V → V → ℝ) :
    cut w p = (∑ u, ∑ v, w u v) - ∑ i, ∑ u ∈ block p i, ∑ v ∈ block p i, w u v := by
  have eq : (∑ i, ∑ u ∈ block p i, ∑ v ∈ block p i, w u v) =
      ∑ u, ∑ v, if p u = p v then w u v else 0 := by
    simp only [block, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    simp [eq_comm]
  rw [eq, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun v _ => by split <;> simp

omit [Fintype V] in
theorem common (S A : Finset V) (c : ℝ) :
    (∑ u ∈ A, ∑ v ∈ A, if u ∈ S ∧ v ∈ S then c else 0) =
      c * (↑(#(S ∩ A)) : ℝ) ^ 2 := by
  have filter : A.filter (· ∈ S) = S ∩ A := by ext; simp [and_comm]
  calc
    _ = ∑ u ∈ A, if u ∈ S then ∑ v ∈ A, if v ∈ S then c else 0 else 0 := by
      refine sum_congr rfl fun u _ => ?_
      by_cases h : u ∈ S <;> simp [h]
    _ = _ := by
      rw [← sum_filter, ← sum_filter, filter, sum_const, sum_const]
      simp only [nsmul_eq_mul]
      ring

def template (a : V → ℝ) (L : Finset (Finset V)) (c : Finset V → ℝ) (u v : V) : ℝ :=
  a u + a v - ∑ S ∈ L, if u ∈ S ∧ v ∈ S then c S else 0

omit [Fintype B] in
theorem off_diagonal (h : Represents w a L c) (p : V → B) :
    cut w p = cut (template a L c) p := by
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases eq : p u = p v
  · simp [eq]
  · have ne : u ≠ v := fun huv => eq (congrArg p huv)
    simp [h u v ne, template]

omit [Fintype V] in
theorem block_cost (a : V → ℝ) (L : Finset (Finset V)) (c : Finset V → ℝ) (A : Finset V) :
    (∑ u ∈ A, ∑ v ∈ A, template a L c u v) =
      2 * (#A : ℝ) * (∑ u ∈ A, a u) - ∑ S ∈ L, c S * (↑(#(S ∩ A)) : ℝ) ^ 2 := by
  simp only [template, sum_sub_distrib, sum_add_distrib]
  congr 1
  · simp only [sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  · calc
      _ = ∑ S ∈ L, ∑ u ∈ A, ∑ v ∈ A, if u ∈ S ∧ v ∈ S then c S else 0 := by
        rw [sum_comm (s := L)]
        exact sum_congr rfl fun u _ => sum_comm
      _ = _ := sum_congr rfl fun S _ => common S A (c S)

theorem cost_formula (h : Represents w a L c) (hp : Balanced p n) :
    cut w p = (∑ u, ∑ v, template a L c u v) - 2 * (n : ℝ) * (∑ u, a u) + energy L c p := by
  rw [off_diagonal h p, internal]
  simp only [block_cost, hp _, sum_sub_distrib, ← Finset.mul_sum, reindex]
  rw [sum_comm (s := univ) (t := L)]
  simp only [energy, square, ← Finset.mul_sum]
  ring

/-- On balanced assignments the change in cut is the change in weighted
    squared occupancies. See `lem:cost`. -/
theorem cost_difference (h : Represents w a L c) (hp : Balanced p n) (hq : Balanced q n) :
    cut w p - cut w q = energy L c p - energy L c q := by
  rw [cost_formula h hp, cost_formula h hq]
  ring

end BalancedExchange
