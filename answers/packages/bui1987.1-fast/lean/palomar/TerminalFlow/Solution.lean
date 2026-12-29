module

public import TerminalFlow.Flow

public section
open Finset
open TerminalFlow
open scoped Classical

namespace TerminalFlowChallenge

theorem cubic (s e t : ℤ) (hs : 0 ≤ s) (he : 200*e ≤ 201*s)
    (ht : 3*t ≤ s) : s ≤ 10*(3*s-2*e-2*t) := by
  exact TerminalFlow.cubic s e t hs he ht

theorem higher (d s e t : ℤ) (hd : 4 ≤ d) (hs : 0 ≤ s)
    (he : 200*e ≤ 201*s) (ht : 2*t ≤ ((d+1)/2-1)*s) :
    s ≤ 10*(d*s-2*e-2*t) := by
  exact TerminalFlow.higher d s e t hd hs he ht

theorem localSaving (s x g k : ℤ) (hs : 0 ≤ s) (hx : 200*x ≤ 3*s)
    (hg : s ≤ 10*g) (hk : g-2*x ≤ k) : s ≤ 20*k := by
  exact TerminalFlow.localSaving s x g k hs hx hg hk

theorem geometric (k : ℕ → ℝ) (δ : ℝ) (n : ℕ)
    (h : ∀ i, k (i+1) ≤ (1-δ)*k i) :
    δ*(∑ i ∈ range n, k i) + k n ≤ k 0 := by
  exact TerminalFlow.geometric k δ n h

theorem uniformCore (c m old new : ℤ) (hc : m < c)
    (h : new ≤ old - c + m) : new < old := by
  exact TerminalFlow.uniformCore c m old new hc h

theorem residualSum {E : Type} (C : Finset E) (f : E → ℤ) :
    residual C f = (C.card : ℤ) - ∑ e ∈ C, f e := by
  exact TerminalFlow.residualSum C f

theorem residualCount {E : Type} (C : Finset E) (f : E → ℤ)
    (hf : ∀ e ∈ C, -1 ≤ f e ∧ f e ≤ 1) :
    residual C f ≤ 2*((openArcs C f).card : ℤ) := by
  exact TerminalFlow.residualCount C f hf

theorem growth {E : Type} (C : Finset E) (f : E → ℤ)
    (m g : ℤ) (hf : ∀ e ∈ C, -1 ≤ f e ∧ f e ≤ 1)
    (hm : ∑ e ∈ C, f e ≤ m) (hg : m + g ≤ (C.card : ℤ)) :
    g ≤ 2*((openArcs C f).card : ℤ) := by
  exact TerminalFlow.growth C f m g hf hm hg

theorem phases (a : ℕ → ℤ) (k : ℕ) (l u : ℤ)
    (hl : l ≤ a 0) (hu : a k ≤ u)
    (hi : ∀ i, i < k → a i < a (i+1)) : (k : ℤ)+l ≤ u := by
  exact TerminalFlow.phases a k l u hl hu hi

theorem detour (D W x y z : ℝ)
    (hD : 0 < D) (hw : 20*W ≤ D) (hx : x ≥ D-W)
    (hy : y ≥ D-W) (hz : z ≥ D-W) : 2*(D+W) < x+y+z := by
  exact TerminalFlow.detour D W x y z hD hw hx hy hz

theorem segment (D W x y : ℝ)
    (hw : 20*W ≤ D) (hx : x ≥ D-W)
    (h : x+y ≤ 2*(D+W)) : 20*y ≤ 23*D := by
  exact TerminalFlow.segment D W x y hw hx h

theorem vote (j : ℕ) (P B V : Finset ℕ) (truth : Prop)
    (hp : 4*j ≤ P.card) (hb : B.card < j)
    (h : ∀ i, i ∉ B → (i ∈ V ↔ truth ∧ i ∈ P)) :
    decisions (3*j) V ↔ truth := by
  exact TerminalFlow.vote j P B V truth hp hb h

end TerminalFlowChallenge
