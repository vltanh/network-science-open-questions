module

public import CutSearch.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutSearch



/-- A residual bound gives a two-sided estimate. See `lem:sandwich`. -/
theorem sandwich {I : Type} (Q : I → ℝ) (d r : I → I → ℝ) (t : ℝ)
    (x y : I) (h : |r x y| ≤ 4*t*d x y) :
    Q y ≤ estimate Q d r t x y ∧ estimate Q d r t x y ≤ Q y + 8*t*d x y := by
  have h₁ := (abs_le.mp h).1
  have h₂ := (abs_le.mp h).2
  unfold estimate
  constructor <;> linarith

/-- A competitive node contains an endpoint with a small objective gap. See `lem:witness`. -/
theorem nodeWitness {I : Type} (Q : I → ℝ) (d r : I → I → ℝ) (t : ℝ)
    (s x y : I) (ht : 0 ≤ t) (h : |r x y| ≤ 4*t*d x y)
    (hq : Q y ≤ Q x) (hu : Q s ≤ estimate Q d r t x y)
    (hd : d x y ≤ d s x + d s y) :
    Q s - Q (farther d s x y) ≤ 16*t*d s (farther d s x y) := by
  have h₁ := (sandwich Q d r t x y h).2
  have h₂ := mul_le_mul_of_nonneg_left hd ht
  unfold farther
  split
  · rename_i hxy
    linarith [mul_le_mul_of_nonneg_left hxy ht]
  · rename_i hxy
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hxy) ht]

/-- The number of expanded prefixes on one level is bounded by the near set. See `thm:width`. -/
theorem width {I J : Type} (V : Finset I) (P : Finset J)
    (Q : I → ℝ) (d r : I → I → ℝ) (t : ℝ) (s : I) (x y : J → I)
    (pref : I → J) (ht : 0 ≤ t)
    (hf : ∀ j ∈ P, x j ∈ V ∧ y j ∈ V ∧ pref (x j) = j ∧ pref (y j) = j)
    (hb : ∀ j ∈ P, |r (x j) (y j)| ≤ 4*t*d (x j) (y j))
    (hq : ∀ j ∈ P, Q (y j) ≤ Q (x j))
    (hu : ∀ j ∈ P, Q s ≤ estimate Q d r t (x j) (y j))
    (hd : ∀ j ∈ P, d (x j) (y j) ≤ d s (x j) + d s (y j)) :
    P.card ≤ (nearSet V Q d s t).card := by
  let f (j : J) := farther d s (x j) (y j)
  have hmem (j : J) (hj : j ∈ P) : f j ∈ V ∧ pref (f j) = j := by
    obtain ⟨hx, hy, hpx, hpy⟩ := hf j hj
    unfold f farther
    split
    · exact ⟨hy, hpy⟩
    · exact ⟨hx, hpx⟩
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    apply Finset.mem_filter.mpr
    exact ⟨(hmem j hj).1, nodeWitness Q d r t s (x j) (y j) ht
      (hb j hj) (hq j hj) (hu j hj) (hd j hj)⟩
  · intro i hi j hj h
    exact (hmem i hi).2.symm.trans ((congrArg pref h).trans (hmem j hj).2)

/-- Weighted near set counts reduce to individual witness sums. See `lem:weight`. -/
theorem weighted {G I : Type} (S : Finset G) (V : Finset I)
    (N : G → Finset I) (w : G → ℝ) (b : I → ℝ)
    (hs : ∀ g ∈ S, N g ⊆ V)
    (hb : ∀ i ∈ V, (∑ g ∈ S, if i ∈ N g then w g else 0) ≤ b i) :
    (∑ g ∈ S, w g * (N g).card) ≤ ∑ i ∈ V, b i := by
  have hrow (g : G) (hg : g ∈ S) :
      w g * (N g).card = ∑ i ∈ V, if i ∈ N g then w g else 0 := by
    rw [← Finset.sum_filter]
    have hfilter : V.filter (fun i => i ∈ N g) = N g := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hs g hg h, h⟩⟩
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
  exact Finset.sum_le_sum hb

end CutSearch
