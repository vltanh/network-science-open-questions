module

public import BisectionBounds.Main

public section
open Finset
open BisectionBounds

namespace BisectionBoundsChallenge

theorem splitRows (n : ℕ) (E : Energy) (F : Frame n E) (z : Vec) (hn : 0 < n) :
    Rows F z ↔ Split F (fun i => z i / (2 * n)) := by
  exact BisectionBounds.splitRows n E F z hn

theorem rectangle (m : ℕ) (E : Energy) (F : Frame (2 * m) E) (w : Vec)
    (k : ℕ) (hk : k ≤ 2 * m) (hw : ∀ i < k, 2 * w i ≤ 1) :
    ∃ S ⊆ range (2 * m), S.card = m ∧
      ∑ i ∈ range k, w i ≤ ∑ j ∈ S, ∑ i ∈ range k, F.u i j ^ 2 := by
  exact BisectionBounds.rectangle m E F w k hk hw

theorem support (m : ℕ) (u x y : Vec) (hm : 0 < m) (hc : Circle (2 * m) x y) :
    ∃ s, Balanced (2 * m) s ∧
      (inn (2 * m) u x) ^ 2 + (inn (2 * m) u y) ^ 2 ≤ (inn (2 * m) u s) ^ 2 := by
  exact BisectionBounds.support m u x y hm hc

theorem circleTest (m : ℕ) (E : Energy) (B : ℝ) (x y : Vec)
    (hm : 0 < m) (he : E 1 = 0) (hb : BelowRows (2 * m) E B)
    (hc : Circle (2 * m) x y) : 4 * B ≤ E x + E y := by
  exact BisectionBounds.circleTest m E B x y hm he hb hc

theorem completeCap (m : ℕ) (E : Energy) (B : ℝ)
    (hm : 0 < m) (he : E 1 = 0) (hz : E 0 = 0)
    (hs : ∀ x, E x ≤ clique (range (2 * m)) x)
    (hb : BelowRows (2 * m) E B) : B ≤ (m : ℝ) ^ 2 := by
  exact BisectionBounds.completeCap m E B hm he hz hs hb

theorem congestion (n : ℕ) (G : Edges) (C B : ℝ) (hn : 1 < n)
    (hp : 0 < C) (hr : Routed n G C) (hb : AbovePair n (energy G) B) :
    (n : ℝ) ^ 2 ≤ 4 * (n - 1 : ℝ) * C * B := by
  exact BisectionBounds.congestion n G C B hn hp hr hb

theorem pathCap (m : ℕ) (B : ℝ) (hm : 0 < m)
    (hb : BelowRows (2 * m) (pathEnergy (2 * m)) B) :
    2 * (m : ℝ) * B ≤ Real.pi ^ 2 := by
  exact BisectionBounds.pathCap m B hm hb

theorem bridgeFloor (a b : ℕ) (B : ℝ) (ha : 0 < a) (hb : a ≤ b)
    (h : AbovePair (a + b) (bridgeEnergy a b) B) :
    (b : ℝ) * (b - a : ℝ) ≤ 4 * B := by
  exact BisectionBounds.bridgeFloor a b B ha hb h

end BisectionBoundsChallenge
