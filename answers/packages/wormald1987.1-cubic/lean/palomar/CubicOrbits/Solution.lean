module

public import CubicOrbits.Sampling

public section
open Finset
open CubicOrbits
open scoped Classical

namespace CubicOrbitsChallenge

theorem mass (G X : Type) [Group G] [MulAction G X] [Fintype G]
    [∀ y : X, Fintype (MulAction.stabilizer G y)]
    (x : X) [Fintype (MulAction.orbit G x)] :
    (∑ y : MulAction.orbit G x, Fintype.card (MulAction.stabilizer G (y : X))) =
      Fintype.card G := by
  exact CubicOrbits.mass G X x

theorem orbitLaw (G X : Type) [Group G] [MulAction G X] [Fintype G]
    [∀ y : X, Fintype (MulAction.stabilizer G y)]
    (x : X) [Fintype (MulAction.orbit G x)] (q : ℕ) (hq : 0 < q) :
    (∑ y : MulAction.orbit G x, (Fintype.card (MulAction.stabilizer G (y : X)) : ℚ) /
      (q * (Fintype.card G : ℚ))) = 1 / (q : ℚ) := by
  exact CubicOrbits.orbitLaw G X x q hq

theorem ratios (k l g x y : ℕ)
    (hk : k = g*y) (hl : l = g*x) (h : l < k)
    (hx : 0 < x) (hy : y ≤ 3) :
    (x = 1 ∧ y = 2 ∧ k = 2*l) ∨ (x = 1 ∧ y = 3 ∧ k = 3*l) ∨
      (x = 2 ∧ y = 3 ∧ 2*k = 3*l) := by
  exact CubicOrbits.ratios k l g x y hk hl h hx hy

theorem oneTarget (s : Finset ℕ) (c : ℕ → ℕ)
    (h : ∀ i ∈ s, 2 ≤ c i) (hcap : ∑ i ∈ s, c i ≤ 3) :
    s.card ≤ 1 := by
  exact CubicOrbits.oneTarget s c h hcap

theorem positions (a b v z : ℕ) :
    placement a b v z * a.factorial * b.factorial * z.factorial =
      (a + (b + (v + z))).factorial := by
  exact CubicOrbits.positions a b v z

theorem merge (a b v z p j u : ℕ) :
    placement a b v z * (v+p).choose v * a.factorial * b.factorial *
      z.factorial * p.factorial * j.factorial * u.factorial * v.factorial =
    (a + (b + (v + z))).factorial * (v+p).factorial * j.factorial * u.factorial := by
  exact CubicOrbits.merge a b v z p j u

theorem twoPerColumn (q k a b : ℕ) (ha : k ≤ 3*(q*2^a))
    (hb : q*2^b ≤ k) (hq : 0 < q) : b ≤ a+1 := by
  exact CubicOrbits.twoPerColumn q k a b ha hb hq

theorem branch (r w : ℕ → ℚ) (s : Finset ℕ) (h : Weight r w s ≠ 0) :
    (∑ i ∈ s, r i*w i / Weight r w s) = 1 := by
  exact CubicOrbits.branch r w s h

theorem refined (r w : ℕ → ℚ) (s : Finset ℕ) (i : ℕ)
    (hr : r i ≠ 0) (hw : w i ≠ 0) :
    (r i*w i / Weight r w s) / r i / w i = 1 / Weight r w s := by
  exact CubicOrbits.refined r w s i hr hw

theorem telescope (w q : ℕ → ℚ) (n : ℕ)
    (hq : ∀ i ≤ n, q i ≠ 0) :
    chain w q n = (∏ i ∈ range n, w i) * q n / q 0 := by
  exact CubicOrbits.telescope w q n hq

theorem pathLaw (d m q : ℕ → ℚ) (n : ℕ)
    (hq : ∀ i ≤ n, q i ≠ 0) (ht : q n = 1)
    (hm : (∏ i ∈ range n, m i) ≠ 0) :
    (∏ i ∈ range n, m i) * chain (fun i => 1 / (d i * m i)) q n =
      1 / (q 0 * ∏ i ∈ range n, d i) := by
  exact CubicOrbits.pathLaw d m q n hq ht hm

end CubicOrbitsChallenge
