module

public import Triples.Unique

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {V : Type} [Fintype V]

/-- Number of items and total weight after padding. See `lem:total`. -/
theorem total (I D : Type) [Fintype I] [Fintype D]
    (a : I → ℤ) (B T : ℤ) (z : D → ℤ) (r : ℕ)
    (hn : Fintype.card I = 3*r) (ht : ∑ i, a i = (r : ℤ)*B) :
    Fintype.card (Item I D) = 3*(r + Fintype.card D) ∧
    ∑ u, value a B T z u = ((r : ℤ) + Fintype.card D)*(3*T) := by
  constructor
  · simp only [Item, Fintype.card_sum, hn]
    omega
  · simp only [Fintype.sum_sum_type, value, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ht, hn]
    push_cast
    ring

/-- A linear target for distinct input values. See `lem:linear`. -/
theorem linear (I : Type) (a : I → ℤ) (B : ℤ) (r p : ℕ)
    (hr : 1 ≤ r) (hp : 2*B ≤ (p : ℤ))
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ B) (hi : Function.Injective a) :
    Function.Injective (coord p) ∧
    Function.Injective (value a B (28*(r+p : ℤ)) (coord p)) ∧
    ∀ u, 21*(r+p : ℤ) < value a B (28*(r+p : ℤ)) (coord p) u ∧
      value a B (28*(r+p : ℤ)) (coord p) u < 42*(r+p : ℤ) := by
  have hcoord : Function.Injective (coord p) := by
    intro i j he
    apply Fin.ext
    unfold coord at he
    omega
  refine ⟨hcoord, ?_, ?_⟩
  · intro u v he
    rcases u with i|i|i|i <;> rcases v with j|j|j|j <;>
      simp only [value] at he <;> try omega
    · exact congrArg Sum.inl (hi (by omega : a i = a j))
    all_goals
      have hij : i = j := hcoord (by omega)
      rw [hij]
  · rintro (i|i|i|i)
    · have h := ha i
      simp only [value]
      omega
    all_goals
      have h := i.isLt
      simp only [value, coord]
      omega

/-- An arbitrary number of padding triples at a fixed target. See `thm:repetition`. -/
theorem repetition (I D : Type) (a : I → ℤ) (B r : ℤ)
    (hr : 1 ≤ r) (hB : 0 ≤ B) (ha : ∀ i, 0 ≤ a i ∧ 2*a i ≤ B) :
    (∀ u, 21*(r+B) < value a B (28*(r+B)) (fun _ : D => 0) u ∧
      value a B (28*(r+B)) (fun _ : D => 0) u < 42*(r+B)) ∧
    ((∃ S, Solution (value a B (28*(r+B)) (fun _ : D => 0)) (84*(r+B)) S) ↔
      ∃ R, Solution a B R) := by
  constructor
  · rintro (i|i|i|i) <;> simp only [value]
    · have h := ha i
      omega
    all_goals omega
  · rw [show 84*(r+B) = 3*(28*(r+B)) by ring]
    constructor
    · rintro ⟨S,hs⟩
      exact ⟨_,(restriction _ _ _ _ _ _ S hs).1⟩
    · rintro ⟨R,hr'⟩
      exact ⟨_,extension _ _ _ _ _ _ R hr'⟩

end Triples
