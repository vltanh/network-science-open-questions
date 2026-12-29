module

public import Triples.Pattern

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {V : Type} [Fintype V]

/-- Original items in a solution form a solution on their own. See `lem:restriction`. -/
theorem restriction (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (S : Item I D → Item I D → Prop) (hs : Solution (value a B T z) (3*T) S) :
    Solution a B (restrictToInput S) ∧ ∀ i j, ¬ S (base i) (Sum.inr j) := by
  have orig (i : I) : ∃ j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a i + a j + a k = B ∧
      ∀ u, S (base i) u ↔ u = base i ∨ u = base j ∨ u = base k := by
    obtain ⟨v,w,hij,hik,hjk,e,h⟩ := hs.2 (base i)
    rcases v with j|j|j|j <;> rcases w with k|k|k|k <;>
      simp only [value] at e <;> try omega
    simp only [base, ne_eq, Sum.inl.injEq] at hij hik hjk
    exact ⟨j,k,hij,hik,hjk,by omega,h⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j e
    funext u
    exact congrFun (hs.1 _ _ e) (base u)
  · intro i
    obtain ⟨j,k,hij,hik,hjk,e,h⟩ := orig i
    refine ⟨j,k,hij,hik,hjk,e,fun u => ?_⟩
    simpa [restrictToInput, base] using h (base u)
  · intro i j
    obtain ⟨k,l,_,_,_,_,h⟩ := orig i
    rw [h]
    simp [base]

/-- Each solution extends by grouping the padding items by index. See `lem:extension`. -/
theorem extension (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (R : I → I → Prop) (hr : Solution a B R) :
    Solution (value a B T z) (3*T) (extend R) := by
  constructor
  · rintro (x|i) (y|j) h
    · funext u
      cases u <;> simp only [extend, hr.1 x y h]
    · exact False.elim h
    · exact False.elim h
    · change key i = key j at h
      funext u
      cases u <;> simp only [extend, h]
  · rintro (x|i|i|i)
    · obtain ⟨y,w,hxy,hxw,hyw,e,h⟩ := hr.2 x
      refine ⟨base y,base w,?_,?_,?_,?_,?_⟩
      · simpa [base] using hxy
      · simpa [base] using hxw
      · simpa [base] using hyw
      · simp only [value]
        omega
      · rintro (u|u) <;> simp [base, extend, h]
    · refine ⟨second i, third i, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        first
        | rintro (u|u|u|u) <;> simp [extend, key, second, third, eq_comm]
        | solve | simp [value]; omega
    · refine ⟨third i, first i, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        first
        | rintro (u|u|u|u) <;> simp [extend, key, first, third, eq_comm]
        | solve | simp [value]; omega
    · refine ⟨first i, second i, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        first
        | rintro (u|u|u|u) <;> simp [extend, key, first, second, eq_comm]
        | solve | simp [value]; omega

end Triples
