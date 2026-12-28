module

public import CubicPrecision.Final

public section
open Finset
open scoped Classical
open CubicPrecision

namespace CubicPrecisionChallenge

theorem fraction {i : ℕ} {x y : ℚ} (hp : (rows i).1.pair x y) (hx : 0 < x) :
    y ≤ 48 * (4 + 2*(i:ℚ))^3 * x := by
  exact CubicPrecision.fraction hp hx

theorem chopping {F : ℕ} (hF : 1 ≤ F) {x : ℚ} (hx : 0 ≤ x) :
    (1 - 2 / (2:ℚ)^F)*x ≤ chop F x ∧ chop F x ≤ x ∧ chop F (chop F x) = chop F x := by
  exact CubicPrecision.chopping hF hx

theorem evaluation {F : ℕ} (hF : 1 ≤ F) (a : Expr) :
    (1 - 2 / (2:ℚ)^F * (a.depth:ℚ))*a.eval id ≤ a.eval (chop F) ∧
    a.eval (chop F) ≤ a.eval id := by
  exact CubicPrecision.evaluation hF a

theorem threshold {F : ℕ} {y a : ℚ} (hF : 1 ≤ F) (hy : 0 < y) (ha : 0 ≤ a)
    (hay : a ≤ y) (h : chop F a = a) :
    ticks F y a = ⌈(2:ℚ)^F * a / y⌉₊ := by
  exact CubicPrecision.threshold hF hy ha hay h

theorem emptyTerm {F : ℕ} (hF : 1 ≤ F) (d : Draw) (h : d.item.eval id = 0) :
    d.sample F = 0 := by
  exact CubicPrecision.emptyTerm hF d h

theorem localError {F n : ℕ} (hn : 4 ≤ n) (hF : 1024*(n:ℚ)^4 ≤ 2^F)
    {d : Draw} (hd : d.admits n) :
    let δ := 160*(n:ℚ)^3 / 2^F
    (1-δ)*d.prob ≤ d.sample F ∧ d.sample F ≤ (1+δ)*d.prob := by
  exact CubicPrecision.localError hn hF hd

theorem eventError {F n : ℕ} (hn : 4 ≤ n) (hF : 1024*(n:ℚ)^4 ≤ 2^F)
    {α : Type} (s : Finset α) (paths : α → List Draw) (h : ∀ t ∈ s, traceOK n (paths t)) :
    let e := 960*(n:ℚ)^4 / 2^F
    let p := ∑ t ∈ s, mass Draw.prob (paths t)
    let q := ∑ t ∈ s, mass (Draw.sample F) (paths t)
    (1-e)*p ≤ q ∧ q ≤ (1+e)*p := by
  exact CubicPrecision.eventError hn hF s paths h

theorem sufficient {F n : ℕ} {ε : ℚ} (hn : 4 ≤ n) (he : 0 < ε)
    (hF : precision n ε ≤ F) {α : Type} (s : Finset α) (paths : α → List Draw)
    (h : ∀ t ∈ s, traceOK n (paths t)) :
    let p := ∑ t ∈ s, mass Draw.prob (paths t)
    let q := ∑ t ∈ s, mass (Draw.sample F) (paths t)
    (1-ε)*p ≤ q ∧ q ≤ (1+ε)*p := by
  exact CubicPrecision.sufficient hn he hF s paths h

end CubicPrecisionChallenge
