module

public import EdgePoles.Stars

public section
open Finset
open EdgePoles
open scoped Classical

namespace EdgePolesChallenge

theorem negative :
    line witness (put witness (fun x _ => sign x)) 2 (-1) ∧
    line witness (put witness (fun _ y => sign y)) (-1) 2 ∧
    factor 2 (-1) = factor (-1) 2 ∧ (2 : ℂ) ≠ -1 := by
  exact EdgePoles.negative

theorem simple {I : Type} [Fintype I] (w a : I → ℂ)
    (hw : ∀ i, w i ≠ 0) (ha : Function.Injective a) : SimplePair w a := by
  exact EdgePoles.simple w a hw ha

theorem separate {I : Type} [Fintype I] (w w' : I → ℂ)
    (hw : (∑ i, w i) ≠ 0) (hne : (∑ i, w i) ≠ ∑ i, w' i) :
    ¬ ∃ e : (I → ℂ) ≃ₗ[ℂ] (I → ℂ), ∀ x, e (action w x) = action w' (e x) := by
  exact EdgePoles.separate w w' hw hne

theorem atPole {I : Type} [Fintype I] [DecidableEq I] (w a : I → ℂ) (i : I) :
    (-(sumRank w * Matrix.diagonal a)).charpoly.eval (a i) = residue a w i := by
  exact EdgePoles.atPole w a i

theorem prescribe {I : Type} [Fintype I] [DecidableEq I] (w a s : I → ℂ)
    (ha : Function.Injective a) (hr : ∀ i, residue a w i = ∏ j, (a i - s j)) :
    (-(sumRank w * Matrix.diagonal a)).charpoly = target s := by
  exact EdgePoles.prescribe w a s ha hr

theorem embedding {I L R : Type} [Fintype I] [Fintype L] [Fintype R]
    (G : L → R → Prop) (p : L → ℂ) (q : I → R → ℂ) (a c : I → ℂ) (b : ℂ)
    (ha : ∀ i, a i + 1 ≠ 0) (hs : Signals G p q a c b) :
    Function.Injective (lift G p q a) ∧ ∀ v,
      first G (lift G p q a v) = lift G p q a (action (weights a c b) v) ∧
      second G (lift G p q a v) = lift G p q a (diag (poles a) v) := by
  exact EdgePoles.embedding G p q a c b ha hs

end EdgePolesChallenge
