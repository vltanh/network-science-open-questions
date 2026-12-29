module

public import CutAdvice.Heights

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutAdvice

variable {V : Type} [Fintype V]

/-- Every separating cut has the same increment. See `lem:translate`. -/
theorem translates (I : Type) [Fintype I] (w : I → I → ℝ) (x y h : I → ℝ)
    (z D : ℝ) (S : Finset I) :
    splitCost w (x+h) (y+h) (z+D) S = splitCost w x y z S + (D+∑ i, h i) := by
  unfold splitCost
  simp only [Pi.add_apply, sum_add_distrib]
  linarith [sum_add_sum_compl S h]

/-- Terminal links pay for their endpoints on the opposite sides. See `lem:leaves`. -/
theorem leafCuts (I : Type) [Fintype I] (w : I → I → ℝ)
    (s t : I) (K : ℝ) (S : Finset I) :
    splitCost w (port s K) (port t K) 0 S = cross w S +
      (if s ∈ S then 0 else K) + (if t ∈ S then K else 0) := by
  simp [splitCost, port, sum_ite_eq']
  split_ifs <;> ring

/-- A strict threshold leaves only the terminal stars. See `thm:terminal`. -/
theorem terminalStars (I : Type) [Fintype I] (w : I → I → ℝ)
    (s t : I) (K : ℝ) (S : Finset I) (h : I → ℝ) (D : ℝ)
    (hk : 0 < K) (hp : ∀ A : Finset I, A.Nonempty → A ≠ univ → 0 < cross w A)
    (hf : ∀ A : Finset I, s ∈ A → t ∉ A → K < cross w A) :
    (K+(D+∑ i, h i) ≤ splitCost w (port s K+h) (port t K+h) (0+D) S) ∧
    (splitCost w (port s K+h) (port t K+h) (0+D) S = K+(D+∑ i, h i)
      ↔ S = ∅ ∨ S = univ) := by
  rw [translates, leafCuts]
  by_cases he : S = ∅
  · subst S
    simp [cross, add_comm]
  by_cases hu : S = univ
  · subst S
    simp [cross, add_comm]
  have hx := hp S (ne_empty_iff_nonempty.mp he) hu
  simp only [he, hu, or_self, iff_false]
  have hlt : K < cross w S + (if s ∈ S then 0 else K) + (if t ∈ S then K else 0) := by
    by_cases hs : s ∈ S
    · by_cases ht : t ∈ S
      · rw [ite_eq_left hs, ite_eq_left ht]
        linarith
      · simpa [hs, ht] using hf S hs ht
    · rw [ite_eq_right hs]
      split <;> linarith
  constructor <;> linarith

end CutAdvice
