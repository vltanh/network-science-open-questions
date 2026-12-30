module

public import HallTables.Pivot

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HallTables


open scoped BigOperators

private lemma atStep {q : ℕ} (i j : Fin q) (S : Finset (Fin q)) (x y : Point q) (a : ℕ)
    (ne : j ≠ i) (fresh : j ∉ S) :
    halfLine i j a (y j) ∧ aligned i S x (Function.update y j a) ↔
      x j = a ∧ aligned i (insert j S) x y := by
  constructor
  · rintro ⟨h,hx⟩
    have ht : x j = a := by simpa [fresh] using hx j ne
    refine ⟨ht, ?_⟩
    intro k hk
    by_cases hj : k = j
    · subst k;simpa [ht] using h
    · simpa [hj] using hx k hk
  · rintro ⟨rfl,h⟩
    refine ⟨by simpa using h j ne,?_⟩
    intro k hk
    by_cases hj : k = j
    · subst k; simp [fresh]
    · simpa [hj] using h k hk

/-- One coordinate can be processed by a strict suffix or an inclusive prefix sum. See `lem:sweep`. -/
theorem sweep {q : ℕ} (A : Finset (Point q)) (f : Point q → ℚ)
    (i j : Fin q) (S : Finset (Fin q)) (y : Point q)
    (bound : ℕ) (cap : ∀ x ∈ A, x j ≤ bound) (ne : j ≠ i) (fresh : j ∉ S) :
    stage A f i (insert j S) y =
      ∑ a ∈ range (bound+1), if halfLine i j a (y j)
        then stage A f i S (Function.update y j a) else 0 := by
  unfold stage
  have distribute (P : Prop) [Decidable P] (g : Point q → ℚ) :
      (if P then ∑ x ∈ A, g x else 0) = ∑ x ∈ A, if P then g x else 0 := by
    by_cases h : P <;> simp [h]
  simp only [distribute]
  rw [sum_comm (s:=range (bound+1))]
  refine sum_congr rfl fun x hx => ?_
  have le := cap x hx
  simp only [← ite_and,atStep i j S x y _ ne fresh]
  rw [sum_eq_single (x j)]
  · simp
  · intro a _ h
    simp [Ne.symm h]
  · intro h
    simp at h
    omega

/-- Signed sweeps compute multiplication by the projected complete function. See `thm:transfer`. -/
theorem transfer {q : ℕ} [NeZero q] (H : ℕ → Point q → ℚ) (recurrence : Newton H)
    (A : Finset (Point q)) (f : Point q → ℚ) (y : Point q) (r : ℕ)
    (deg : ∀ x ∈ A, mass y = mass x + r) :
    (∑ i : Fin q, (-1:ℚ)^i.val * stage A f i univ y) =
      ∑ x ∈ A, if x ≤ y then f x * H r (y - x) else 0 := by
  unfold stage
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have h := deg x hx
  have w := pivot x y (by omega)
  have sum : (∑ i : Fin q, if aligned i univ x y then (-1:ℚ)^i.val * f x else 0) =
      (if x ≤ y then 1 else 0) * f x := by
    rw [← w,sum_mul]
    simp
  rw [sum]
  split
  · rename_i le
    have diff : mass (y - x) = r := by
      have e : mass (y-x) + mass x = mass y := by
        unfold mass
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => Nat.sub_add_cancel (le j)
      omega
    rw [newton H recurrence,ite_eq_left diff,mul_one,one_mul]
  · exact zero_mul _

end HallTables
