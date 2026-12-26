module

public import ParallelElements.Intervals

public section

namespace ParallelElements

open Finset
variable {V : Type*} {d : V → ℕ} {S A B : Finset V}
  {g f : Net V} {x y : V} {b p k m : ℕ}

private theorem lower_step {l : V → ℕ} {r ε z : ℕ} (hz : 2 ≤ z)
    (w : r + (∑ x ∈ S, (z - l x)) ≤ ε + 2*z)
    (none : r ≤ ε + 2*(z-1)) (one : ∀ x ∈ S, r ≤ ε + (z-1) + l x) :
    r + (∑ x ∈ S, (z-1 - l x)) ≤ ε + 2*(z-1) := by
  let A := S.filter fun x ↦ l x < z
  have support : (∑ x ∈ S, (z-1 - l x)) = ∑ x ∈ A, (z-1 - l x) := by
    unfold A
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    split <;> omega
  by_cases few : A.card ≤ 1
  · rw [support]
    by_cases empty : A.card = 0
    · rw [card_eq_zero.mp empty,sum_empty]
      omega
    obtain ⟨x,ex⟩ := card_eq_one.mp (show A.card = 1 by omega)
    have hx : x ∈ A := ex.symm ▸ mem_singleton_self x
    have := one x (mem_filter.mp hx).1
    rw [ex,sum_singleton]
    omega
  have loss : (∑ x ∈ S, (z-1 - l x)) + A.card = ∑ x ∈ S, (z - l x) := by
    unfold A
    rw [card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    split <;> omega
  omega

private theorem upper_step {u δ : V → ℕ} {r ε z : ℕ} (hz : 2 ≤ z) (e : ε ≤ 1)
    (small : ∀ x ∈ S, δ x ≤ 1) (budget : (∑ x ∈ S, δ x) ≤ 2*r)
    (zero : ε = 1 → (∑ x ∈ S, δ x) = 0)
    (w : ε + 2*z ≤ r + ∑ x ∈ S, min (u x) (z - δ x)) :
    ε + 2*(z-1) ≤ r + ∑ x ∈ S, min (u x) (z-1 - δ x) := by
  let A := S.filter fun x ↦ z - δ x ≤ u x
  let f := fun x ↦ min (u x) (z-1 - δ x)
  change ε + 2*(z-1) ≤ r + ∑ x ∈ S, f x
  by_cases few : A.card ≤ 2
  · have loss : (∑ x ∈ S, f x) + A.card = ∑ x ∈ S, min (u x) (z - δ x) := by
      unfold A
      rw [card_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      have := small x hx
      unfold f
      split <;> omega
    omega
  have sub : A ⊆ S := filter_subset _ _
  have bs : (∑ x ∈ A, δ x) ≤ ∑ x ∈ S, δ x :=
    sum_le_sum_of_subset sub
  have bc : (∑ x ∈ A, δ x) ≤ A.card := by
    calc
      _ ≤ ∑ _ ∈ A, 1 := sum_le_sum fun x hx ↦ small x (sub hx)
      _ = A.card := by simp
  have eq : (∑ x ∈ A, f x) + (∑ x ∈ A, δ x) = A.card * (z-1) := by
    rw [← sum_add_distrib]
    apply sum_const_nat
    intro x hx
    have b := small x (sub hx)
    have : z - δ x ≤ u x := (mem_filter.mp hx).2
    unfold f
    omega
  have fs : (∑ x ∈ A, f x) ≤ ∑ x ∈ S, f x :=
    sum_le_sum_of_subset sub
  have mul := Nat.mul_le_mul_right (z-2) (show 2 ≤ A.card by omega)
  have decomp : A.card * (z-1) = A.card * (z-2) + A.card := by
    conv => lhs; rhs; rw [show z-1 = z-2 + 1 by omega]
    rw [Nat.mul_add,Nat.mul_one]
  omega

theorem descend {l u δ : V → ℕ} {r ε z : ℕ} (hz : 2 ≤ z) (e : ε ≤ 1)
    (small : ∀ x ∈ S, δ x ≤ 1) (budget : (∑ x ∈ S, δ x) ≤ 2*r)
    (zero : ε = 1 → (∑ x ∈ S, δ x) = 0)
    (w : Window S l u δ r ε z) (none : r ≤ ε + 2*(z-1))
    (one : ∀ x ∈ S, r ≤ ε + (z-1) + l x) :
    Window S l u δ r ε (z-1) := by
  refine ⟨?_,lower_step hz w.2.1 none one,upper_step hz e small budget zero w.2.2⟩
  intro x hx
  have := small x hx
  have := w.1 x hx
  omega

end ParallelElements

