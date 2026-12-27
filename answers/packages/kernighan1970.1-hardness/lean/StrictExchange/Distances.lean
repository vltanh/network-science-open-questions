module

public import StrictExchange.Classification

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X B : Type} [Fintype X] {x y z : X → B} {n r : ℕ}

theorem perm_lost (x y : X → B) (σ : Equiv.Perm B) (i j : B) :
    lost x (σ ∘ y) i j = lost x y i (σ.symm j) := by
  simp [lost, ne_eq, Equiv.eq_symm_apply]

theorem off_diag (bal : Balanced x n) (y : X → B) {i j : B} (ne : j ≠ i) :
    (n : ℤ) ≤ lost x y i i + lost x y i j := by
  rw [← bal i, load, lost, lost, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [← mul_add]
  have one : 1 ≤ bit (y u ≠ i) + bit (y u ≠ j) := by
    by_cases same : y u = i
    · simp [same, Ne.symm ne, bit]
    · rw [bit_yes same]
      exact le_add_of_nonneg_right (bit_nn _)
  simpa only [mul_one] using bit_times (x u = i) one

theorem least_lost (bal : Balanced x n) (moves : ∀ i, lost x y i i = (r : ℤ))
    (small : 2*r < n) (i j : B) :
    (r : ℤ) ≤ lost x y i j ∧ (j ≠ i → (r : ℤ) < lost x y i j) := by
  by_cases eq : j = i
  · simp [eq, moves]
  have e := off_diag bal y eq
  rw [moves] at e
  omega

theorem breaks_blocks (bal : Balanced x n) (moves : ∀ i, lost x y i i = (r : ℤ))
    (small : 2*r < n) (pos : 0 < r) (same : Same y z) (i j : B) :
    ¬∀ u, x u = i → z u = j := by
  rintro keeps
  have none : lost x z i j = 0 := by
    unfold lost
    refine sum_eq_zero fun u _ => ?_
    by_cases e : x u = i
    · simp [keeps u e, bit]
    · simp [e]
  obtain ⟨σ,rfl⟩ := same
  rw [perm_lost] at none
  have := (least_lost bal moves small i (σ.symm j)).1
  omega

variable [Fintype B]

/-- Retaining strictly more than half of every old block fixes
    the unique optimal matching of names. See `lem:nearest`. -/
theorem nearest (bal : Balanced x n) (moves : ∀ i, lost x y i i = (r : ℤ))
    (small : 2*r < n) (same : Same y z) :
    distance x y ≤ distance x z ∧ (distance x y = distance x z → z = y) := by
  obtain ⟨σ, rfl⟩ := same
  rw [distance_lost, distance_lost]
  have le (i : B) (_ : i ∈ univ) : lost x y i i ≤ lost x (σ ∘ y) i i := by
    rw [perm_lost, moves]
    exact (least_lost bal moves small i _).1
  refine ⟨sum_le_sum le, fun eq => ?_⟩
  funext u
  have fixed : σ.symm (y u) = y u := by
    by_contra ne
    apply (sum_lt_sum le ⟨y u, mem_univ _, ?_⟩).ne eq
    rw [perm_lost, moves]
    exact (least_lost bal moves small _ _).2 ne
  exact (σ.symm.injective ((σ.symm_apply_apply (y u)).trans fixed.symm))

end StrictExchange
end
