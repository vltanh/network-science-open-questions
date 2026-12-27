module

public import BalancedExchange.Special

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Nonempty B]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}
  {c : Finset V → ℝ} {fee : V → ℝ} {l h : Finset V → B} {g : ℝ}

variable {w : V → V → ℝ} {z : V → ℝ}

/-- A certificate using only swaps outside the exceptional block
    and short trades involving that block. See `thm:augmented-gap`. -/
theorem augmented_gap (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hp : Reserved p n) (hq : Reserved q n)
    (stable : ∀ u v, p u ≠ none → p v ≠ none →
      augmented w z p ≤ augmented w z (exchange p u v))
    (bound : ∀ u v r, p u = none → p v ≠ none → Reserved r n → Trade p r u v →
      edits p r ≤ n + 1 → augmented w z p - augmented w z r ≤ g) :
    augmented w z p - augmented w z q ≤
      (↑(#(block p none \ block q none)) : ℝ) * g := by
  obtain ⟨a, L, c, lam, pos, rep⟩ := positive_representation sym four
  let fee (v : V) := 2 * (a v - z v)
  have bd (u v : V) (hu : p u ≠ none) (hv : p v ≠ none) :
      objective L c fee p ≤ objective L c fee (exchange p u v) := by
    apply sub_nonpos.mp
    rw [← distinguished_difference rep hp (hp.swap hu hv)]
    exact sub_nonpos.mpr (stable _ _ hu hv)
  have even := equity lam pos hp bd
  rw [distinguished_difference rep hp hq]
  refine trade_gap lam (fun S hs => (pos S hs).le) hp hq even ?_
  intro u v r hu hv hr tr _ cost
  rw [← distinguished_difference rep hp hr]
  exact bound _ _ _ hu hv hr tr cost

/-- An improvement exists within n + 1 edits whenever the ordinary
    matrix is four-point and swaps between ordinary blocks cannot help.
    See `thm:radius`. -/
theorem radius (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hp : Reserved p n) (hq : Reserved q n)
    (stable : ∀ u v, p u ≠ none → p v ≠ none →
      augmented w z p ≤ augmented w z (exchange p u v))
    (better : augmented w z q < augmented w z p) :
    ∃ u v r, p u = none ∧ p v ≠ none ∧ Reserved r n ∧ Trade p r u v ∧
      edits p r ≤ n + 1 ∧ augmented w z r < augmented w z p := by
  by_contra! fail
  have bound := augmented_gap (g := 0) sym four hp hq stable
    (fun u v r hu hv hr tr cost => sub_nonpos.mpr (fail u v r hu hv hr tr cost))
  rw [mul_zero] at bound
  exact (not_lt_of_ge (sub_nonpos.mp bound)) better

end BalancedExchange
