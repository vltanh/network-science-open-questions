module

public import PathMinors.Augment

@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section

namespace PathMinors

variable {V R : Type} [CommRing R] [Fintype V]

theorem local_sum (A : Matrix V V R) (D : V → V → Prop) (U : Finset V)
    (τ σ : Perm V) (x : V) :
    (∑ l ∈ choices D U τ σ x, localWeight A U σ x l) =
      if x ∈ U then residual A D (σ x) (τ x) else edge A D (σ x) x := by
  by_cases h : x ∈ U
  · simp [choices, localWeight, h, residual]
  by_cases e : σ x = x
  · simp [choices, localWeight, h, e, edge]
  by_cases d : D (σ x) x <;> simp [choices, localWeight, h, e, d, edge]

/-- Every minor is a finite signed sum over diagrams. See `thm:all`. -/
theorem all_minors (A : Matrix V V R) {D : V → V → Prop} (h : Acyclic D)
    (U : Finset V) (τ : Perm V) : minor (paths A) U τ = diagrams A D U τ := by
  rw [minor_sum A h, diagrams]
  apply sum_congr rfl
  intro σ _
  simp_rw [← local_sum A D U τ σ]
  rw [prod_univ_sum]

/-- Strictly increasing arcs are acyclic. See `lem:ranks`. -/
theorem increasing (D : V → V → Prop) (r : V → ℕ) (up : ∀ i j, D i j → r i < r j) :
    Acyclic D := by
  refine ⟨fun i h => (lt_irrefl _ (up i i h)), ?_⟩
  intro σ m
  by_contra ne
  have diff : ∃ i, σ i ≠ i := by
    by_contra diff
    push Not at diff
    exact ne (Equiv.ext diff)
  obtain ⟨i, hi⟩ := diff
  have l : ∑ x, r (σ x) < ∑ x, r x := by
    refine sum_lt_sum ?_ ⟨i, mem_univ _, up _ _ (m i hi)⟩
    intro j _
    by_cases e : σ j = j
    · exact (congrArg r e).le
    · exact (up _ _ (m j e)).le
  rw [Equiv.sum_comp] at l
  exact (lt_irrefl _ l)

omit [Fintype V] in
theorem later {A : Matrix V V R} {r : V → ℕ} (inc : ∀ x y, A x y ≠ 0 → r x < r y)
    (i : V) (l : List V) (nz : cost A i l ≠ 0) (z : V) (mem : z ∈ l) : r i < r z := by
  induction l generalizing i with
  | nil => simp at mem
  | cons k l ih =>
    rw [cost] at nz
    have a := inc i k (left_ne_zero_of_mul nz)
    rcases List.mem_cons.mp mem with rfl | e
    · exact a
    · exact a.trans (ih k (right_ne_zero_of_mul nz) e)

theorem no_returns {A : Matrix V V R} {D : V → V → Prop} {r : V → ℕ}
    (up : ∀ i j, D i j → r i < r j) (supp : ∀ i j, A i j ≠ 0 → D i j)
    (i j : V) : residual A D i j = if i = j then 1 else 0 := by
  rw [residual, Matrix.of_apply, tips, sum_filter, split]
  have inc (x y : V) (e : A x y ≠ 0) : r x < r y := up _ _ (supp _ _ e)
  have a : ∀ k, ∀ l ∈ simple k j,
      (if rule D i (k :: l) then signed A i (k :: l) else 0) = 0 := by
    intro k l _
    by_cases z : cost A i (k :: l) = 0
    · simp [signed, z]
    have d := supp i k (left_ne_zero_of_mul (show A i k * cost A k l ≠ 0 from z))
    have n : i ∉ k :: l := fun h => lt_irrefl _ (later inc i (k :: l) z i h)
    simp only [rule, n, d, iff_true, ite_false]
  rw [sum_eq_zero (fun k _ => sum_eq_zero (a k)), add_zero]
  simp [rule, signed, cost]

/-- Acyclic support leaves only disjoint linkings. See `thm:dag`. -/
theorem acyclic_minors (A : Matrix V V R) (D : V → V → Prop) (r : V → ℕ)
    (up : ∀ i j, D i j → r i < r j) (supp : ∀ i j, A i j ≠ 0 → D i j)
    (U : Finset V) (τ : Perm V) : minor (paths A) U τ = linking A D U τ := by
  rw [minor_sum A (increasing D r up), linking]
  simp_rw [no_returns up supp]

end PathMinors
