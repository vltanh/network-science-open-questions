module

public import ScoreLift.Staircase
public import ScoreLift.Recovery

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section

namespace ScoreLift

theorem coefficient_count (s : List ℕ) : kostka s = queryCount s := by
  obtain ⟨_, P, he, hu, _, hc⟩ := staircase s.length
  have h : stairSchur s.length = P := by
    apply hu
    let X := (MvPolynomial.X : Fin s.length → MvPolynomial (Fin s.length) ℤ)
    exact Classical.epsilon_spec (p := fun Q : MvPolynomial (Fin s.length) ℤ =>
      (Matrix.vandermonde (fun i => X i ^ 2)).det = (Matrix.vandermonde X).det * Q)
      ⟨P, he⟩
  rw [kostka, h, hc, Int.toNat_natCast, queryCount]

/-- Sorting corresponds to relabelling the tournament and preserves the band.
See `thm:content`. -/
theorem contentCount (s : List ℕ) :
    Antitone (content s).get ∧ (content s).length = s.length ∧
    unaryLength (content s) = unaryLength s ∧
    (∀ E : ℝ, band s E → band (content s) E) ∧
    kostka (content s) = queryCount s := by
  let σ := Tuple.sortDesc s.get
  have len : (content s).length = s.length := List.length_ofFn
  let e := (Fin.castOrderIso len).toEquiv.trans σ
  have he (i) : (content s).get i = s.get (e i) := List.get_ofFn _ _
  refine ⟨?_,len,?_,?_,?_⟩
  · intro i j hij
    rw [he, he]
    exact Tuple.antitone_sortDesc s.get ((Fin.castOrderIso len).monotone hij)
  · rw [unaryLength, unaryLength, len]
    have hh := List.sum_ofFn (f := s.get)
    rw [List.ofFn_get] at hh
    have ha : (content s).sum = s.sum := by
      rw [content, List.sum_ofFn, hh]
      exact Equiv.sum_comp σ s.get
    rw [ha]
  · intro E h i
    rw [he, congrArg (Nat.cast : ℕ → ℝ) len]
    exact h (e i)
  · rw [coefficient_count, queryCount, queryCount]
    exact Nat.card_congr (Recovery.relabel e s.get _ he).symm

/-- An oracle for positive staircase coefficients on nearly equal decreasing
contents suffices to decode the original binary table count. See `thm:kostka-decode`. -/

theorem kostkaRecovery (α : ℝ) (hα : 0 < α) :
    ∃ k : ℕ, 3 ≤ k ∧ ∀ (oracle : List ℕ → ℕ),
      (∀ z : List ℕ, Antitone z.get → 0 < kostka z → band z ((z.length:ℝ)^α) →
          oracle z = kostka z) →
        ∀ r c, decode k r c (((batch k r c).map content).map oracle) =
          Nat.card (Tables r.get c.get) := by
  obtain ⟨k,hk,_,_,_,h⟩ := batchBand α hα
  refine ⟨k,hk,fun oracle ho r c => ?_⟩
  rw [List.map_map]
  apply h
  intro s hs hb
  obtain ⟨hm,hl,_,he,hq⟩ := contentCount s
  refine (ho _ hm ?_ ?_).trans hq
  · rw [hq,queryCount]
    exact Nat.card_pos
  · rw [hl]
    exact he _ hb

end ScoreLift
