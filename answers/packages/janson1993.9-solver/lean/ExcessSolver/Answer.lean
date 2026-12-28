module

public import ExcessSolver.Certificate
public import ExcessSolver.Newton

@[expose] public section
open Finset Function PowerSeries
open scoped Classical
noncomputable section

namespace ExcessSolver

/-- One unit series supplies all coefficient polynomials and every certified recurrence. See `thm:sound`. -/
theorem sound (A G : P) (ha : regular A) (hg : origin G = 1) :
    ∃ f : S, coeff 0 f = 1 ∧ sub f A = 0 ∧
      (∀ d : ℕ, (newton f (sub f G) d).natDegree = d ∧
        (newton f (sub f G) d).leadingCoeff =
          (-origin (part 0 A)/pivot A 1)^d/(d.factorial:ℚ) ∧
        ∀ n : ℕ, (newton f (sub f G) d).eval (n:ℚ) = coeff d (f^n * sub f G)) ∧
      ∀ {ι : Type} (I : Finset ι) (t : ι → Term) (l h d : ℕ),
        (∀ i ∈ I, (t i).order ≤ h) →
        (A ∣ v^l * ∑ i ∈ I, numerator A G h (t i)) →
        ∑ i ∈ I, entry f (sub f G) d (t i) = 0 := by
  obtain ⟨f, ⟨hf, he⟩, _⟩ := construction A ha
  have hp := ha.2.2.2 1 (by decide)
  have h₁ : coeff 1 f = -origin (part 0 A)/pivot A 1 := by
    rw [eq_div_iff hp, mul_comm]
    exact slope A f hf he
  have hl : coeff 1 f ≠ 0 := by
    rw [h₁]
    exact div_ne_zero (neg_ne_zero.mpr ha.2.2.1) hp
  refine ⟨f, hf, he, ?_, ?_⟩
  · intro d
    obtain ⟨hn, ht⟩ := top f (sub f G) hf ((sub_origin f hf G).trans hg) hl d
    rw [h₁] at ht
    exact ⟨hn, ht, fun n => values f (sub f G) hf n d⟩
  · intro ι I t l h d ho hc
    exact certificate I t A G f l h d hf he ha.2.1 ho hc

end ExcessSolver
