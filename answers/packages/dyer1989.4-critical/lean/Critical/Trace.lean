module

public import Critical.Rank

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Critical

variable {V : Type} [Fintype V]

/-- Energy inequality at a binary split. See `lem:tree`. -/
theorem treeEnergy (D : Type) [Fintype D] (x : D → ℝ) (y z : D → ℝ)
    (h : ∀ i, x i = y i + z i) :
    (∑ i, x i ^ 2) ≤ 2 * ∑ i, (y i ^ 2 + z i ^ 2) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [h]
  nlinarith [sq_nonneg (y i - z i)]

/-- A trace lower bound controls the exceptional small singular values. See `lem:trace`. -/
theorem traceBound (I : Type) [Fintype I] (p q : I → ℝ)
    (s ε : ℝ) (he : 0 ≤ ε) (E D : Finset I) (hd : Disjoint E D)
    (h : ∀ i, p i ≤ 1 ∧ q i ≤ 1)
    (hu : ∀ i ∉ E, p i ≤ 1/2+ε ∧ q i ≤ 1/2+ε)
    (hl : ∀ i ∈ D, p i ≤ 1/2-s ∨ q i ≤ 1/2-s)
    (ht : (Fintype.card I : ℝ) ≤ ∑ i, (p i + q i)) :
    s * D.card ≤ 2 * ε * Fintype.card I + E.card := by
  have point (i : I) :
      p i + q i + s * (if i ∈ D then 1 else 0) ≤
      1 + 2*ε + (if i ∈ E then 1 else 0) := by
    by_cases hi : i ∈ E
    · have hni : i ∉ D := disjoint_left.mp hd hi
      rw [ite_eq_left hi, ite_eq_right hni]
      linarith [(h i).1, (h i).2]
    · rw [ite_eq_right hi]
      obtain ⟨h₁,h₂⟩ := hu i hi
      by_cases hj : i ∈ D
      · rw [ite_eq_left hj]
        rcases hl i hj with hh|hh <;> linarith
      · rw [ite_eq_right hj]
        linarith
  have ineq := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_add_distrib,← mul_sum,sum_add_distrib (f := fun _ => 1 + 2*ε),
    sum_boole,sum_boole] at ineq
  simp only [filter_mem_eq_inter,univ_inter,sum_const,card_univ,nsmul_eq_mul] at ineq
  linarith

end Critical
