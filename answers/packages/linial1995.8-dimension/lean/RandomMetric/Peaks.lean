module

public import RandomMetric.Witness

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RandomMetric

variable {V : Type}

variable {C J : Type} [Fintype J] [Nonempty J]
    {G : V → V → Prop} {c : V → C} {s : V → J → ℝ}

omit [Nonempty J] in
theorem selfSum (h : Code G c s) (u : V) :
    ∑ j, s u j * s u j = (Fintype.card J : ℝ) := by
  have he (j : J) : s u j * s u j = 1 := by
    rcases h.sign u j with a | a <;> simp [a]
  simp [he]

theorem Code.distinct (h : Code G c s) {x y : V} (hxy : x ≠ y) (hc : c x = c y) :
    ∃ j, s x j ≠ s y j := by
  by_contra! hz
  have ht := h.corr x y hxy hc
  simp_rw [hz, selfSum h, Nat.abs_cast] at ht
  have hn : 0 < (Fintype.card J : ℝ) := by positivity
  linarith

/-- The classifier takes value one at its vertex and vanishes outside the color. See `lem:peaks`. -/
theorem peaks {V C J : Type} [Fintype J] [Nonempty J]
    (G : V → V → Prop) (c : V → C) (s : V → J → ℝ) (h : Code G c s)
    (u x : V) :
    (x = u → peak c s u (feature c s x) = 1) ∧
    (c x ≠ c u → peak c s u (feature c s x) = 0) ∧
    (x ≠ u → -(1/2) ≤ peak c s u (feature c s x) ∧ peak c s u (feature c s x) ≤ 0) := by
  have hn : 0 < (Fintype.card J : ℝ) := by positivity
  have hz (he : c x ≠ c u) : peak c s u (feature c s x) = 0 := by
    simp [peak, feature, he]
  refine ⟨?_, hz, ?_⟩
  · rintro rfl
    simp [peak, feature, selfSum h, mul_div_cancel_right₀ _ hn.ne']
    norm_num
  intro hx
  by_cases he : c x = c u
  · have hc := h.corr u x (Ne.symm hx) he.symm
    have hp : 5 * (∑ j, s u j * s x j) / (Fintype.card J : ℝ) ≤ 1 := by
      apply (div_le_iff₀ hn).2
      linarith only [hc, le_abs_self (∑ j, s u j * s x j)]
    have hm : -1 ≤ 5 * (∑ j, s u j * s x j) / (Fintype.card J : ℝ) := by
      apply (le_div_iff₀ hn).2
      linarith only [hc, neg_le_abs (∑ j, s u j * s x j)]
    simp [peak, feature, he]
    constructor <;> linarith
  · rw [hz he]
    norm_num

end RandomMetric
