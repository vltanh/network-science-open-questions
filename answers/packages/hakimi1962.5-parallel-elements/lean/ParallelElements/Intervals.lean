module

public import ParallelElements.Matching

public section

namespace ParallelElements

open Finset
variable {V : Type*} {d : V → ℕ} {S A B : Finset V}
  {g f : Net V} {x y : V} {b p k m : ℕ}

private theorem fill (l r : V → ℕ) (ok : ∀ x ∈ S, l x ≤ r x)
    (small : (∑ x ∈ S, l x) ≤ k) (big : k ≤ ∑ x ∈ S, r x) :
    ∃ u : V → ℕ, (∑ x ∈ S, u x) = k ∧ ∀ x ∈ S, l x ≤ u x ∧ u x ≤ r x := by
  classical
  induction k, small using Nat.le_induction with
  | base => exact ⟨l,rfl,fun x hx ↦ ⟨le_rfl,ok x hx⟩⟩
  | succ k _ ih =>
    obtain ⟨u,eq,h⟩ := ih (by omega)
    have more : ∃ x ∈ S, u x < r x := by
      by_contra! no
      have := sum_le_sum no
      omega
    obtain ⟨x,hx,gap⟩ := more
    refine ⟨fun v ↦ u v + if x = v then 1 else 0,?_,?_⟩
    · simp [sum_add_distrib,eq,hx]
    · intro v hv
      have := h v hv
      by_cases e : x = v
      · subst v
        simp only [ite_true]
        omega
      · simpa [e] using this

private theorem parity (d : V → ℕ) (S : Finset V) :
    (∑ x ∈ S, d x) = (∑ x ∈ S, d x%2) + 2*∑ x ∈ S, d x/2 := by
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  omega

theorem intervals {i j : ℕ} (sum : (∑ x ∈ S, d x) = 2*(2*i+3*j)) :
    (∃ a b, Layer a S i ∧ Layer b S j ∧ ∀ x ∈ S, d x = 2*a x + 3*b x) ↔
      (∀ x ∈ S, 3*(d x%2) ≤ d x ∧ d x%2 ≤ j ∧
        lower (d x) i ≤ upper (d x) j) ∧
      (∑ x ∈ S, (d x%2 + 2*lower (d x) i)) ≤ 2*j ∧
      2*j ≤ ∑ x ∈ S, (d x%2 + 2*upper (d x) j) := by
  constructor
  · rintro ⟨a,b,ha,hb,eq⟩
    have point (x) (hx : x ∈ S) :
        3*(d x%2) ≤ d x ∧ d x%2 ≤ j ∧ lower (d x) i ≤ upper (d x) j ∧
        d x%2 + 2*lower (d x) i ≤ b x ∧ b x ≤ d x%2 + 2*upper (d x) j := by
      have := eq x hx
      have ax := ha.2 x hx
      have bx := hb.2 x hx
      have mod : d x%2 = b x%2 := by omega
      have par : b x = b x%2 + 2*(b x/2) := by omega
      unfold lower upper
      rw [mod]
      omega
    refine ⟨fun x hx ↦ ⟨(point x hx).1,(point x hx).2.1,(point x hx).2.2.1⟩,?_⟩
    rw [← hb.1]
    exact ⟨sum_le_sum fun x hx ↦ (point x hx).2.2.2.1,
           sum_le_sum fun x hx ↦ (point x hx).2.2.2.2⟩
  · rintro ⟨point,lo,hi⟩
    rw [sum_add_distrib,← mul_sum] at lo hi
    have par := parity d S
    obtain ⟨u,us,ok⟩ := fill (S := S) (fun x ↦ lower (d x) i)
      (fun x ↦ upper (d x) j) (fun x hx ↦ (point x hx).2.2)
      (k := j - (∑ x ∈ S, d x%2)/2) (by omega) (by omega)
    let b (x : V) := d x%2 + 2*u x
    let a (x : V) := (d x - 3*b x)/2
    have here (x) (hx : x ∈ S) : a x ≤ i ∧ b x ≤ j ∧ d x = 2*a x + 3*b x := by
      have hp := point x hx
      have hu := ok x hx
      unfold lower upper at hu
      unfold a b
      omega
    have bs : (∑ x ∈ S, b x) = 2*j := by
      unfold b
      rw [sum_add_distrib,← mul_sum,us]
      omega
    have eq : ∀ x ∈ S, d x = 2*a x + 3*b x := fun x hx ↦ (here x hx).2.2
    refine ⟨a,b,⟨?_,fun x hx ↦ (here x hx).1⟩,⟨bs,fun x hx ↦ (here x hx).2.1⟩,eq⟩
    rw [sum_congr rfl eq,sum_add_distrib,← mul_sum,← mul_sum,bs] at sum
    omega

end ParallelElements

