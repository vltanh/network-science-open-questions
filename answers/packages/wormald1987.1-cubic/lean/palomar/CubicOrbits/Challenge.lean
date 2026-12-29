module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace CubicOrbits

def placement (a b v z : ℕ) :=
  (a + (b + (v + z))).choose a * (b + (v + z)).choose b *
    ((v + z).choose v * v.factorial)

def Weight (r : ℕ → ℚ) (w : ℕ → ℚ) (s : Finset ℕ) :=
  ∑ i ∈ s, r i * w i

def chain (w : ℕ → ℚ) (q : ℕ → ℚ) (n : ℕ) :=
  ∏ i ∈ range n, w i * q (i+1) / q i

end CubicOrbits
-- END SHARED DEFINITIONS

open CubicOrbits
open scoped Classical

namespace CubicOrbitsChallenge

theorem mass (G X : Type) [Group G] [MulAction G X] [Fintype G]
    [∀ y : X, Fintype (MulAction.stabilizer G y)]
    (x : X) [Fintype (MulAction.orbit G x)] :
    (∑ y : MulAction.orbit G x, Fintype.card (MulAction.stabilizer G (y : X))) =
      Fintype.card G := by sorry

theorem orbitLaw (G X : Type) [Group G] [MulAction G X] [Fintype G]
    [∀ y : X, Fintype (MulAction.stabilizer G y)]
    (x : X) [Fintype (MulAction.orbit G x)] (q : ℕ) (hq : 0 < q) :
    (∑ y : MulAction.orbit G x, (Fintype.card (MulAction.stabilizer G (y : X)) : ℚ) /
      (q * (Fintype.card G : ℚ))) = 1 / (q : ℚ) := by sorry

theorem ratios (k l g x y : ℕ)
    (hk : k = g*y) (hl : l = g*x) (h : l < k)
    (hx : 0 < x) (hy : y ≤ 3) :
    (x = 1 ∧ y = 2 ∧ k = 2*l) ∨ (x = 1 ∧ y = 3 ∧ k = 3*l) ∨
      (x = 2 ∧ y = 3 ∧ 2*k = 3*l) := by sorry

theorem oneTarget (s : Finset ℕ) (c : ℕ → ℕ)
    (h : ∀ i ∈ s, 2 ≤ c i) (hcap : ∑ i ∈ s, c i ≤ 3) :
    s.card ≤ 1 := by sorry

theorem positions (a b v z : ℕ) :
    placement a b v z * a.factorial * b.factorial * z.factorial =
      (a + (b + (v + z))).factorial := by sorry

theorem merge (a b v z p j u : ℕ) :
    placement a b v z * (v+p).choose v * a.factorial * b.factorial *
      z.factorial * p.factorial * j.factorial * u.factorial * v.factorial =
    (a + (b + (v + z))).factorial * (v+p).factorial * j.factorial * u.factorial := by sorry

theorem twoPerColumn (q k a b : ℕ) (ha : k ≤ 3*(q*2^a))
    (hb : q*2^b ≤ k) (hq : 0 < q) : b ≤ a+1 := by sorry

theorem branch (r w : ℕ → ℚ) (s : Finset ℕ) (h : Weight r w s ≠ 0) :
    (∑ i ∈ s, r i*w i / Weight r w s) = 1 := by sorry

theorem refined (r w : ℕ → ℚ) (s : Finset ℕ) (i : ℕ)
    (hr : r i ≠ 0) (hw : w i ≠ 0) :
    (r i*w i / Weight r w s) / r i / w i = 1 / Weight r w s := by sorry

theorem telescope (w q : ℕ → ℚ) (n : ℕ)
    (hq : ∀ i ≤ n, q i ≠ 0) :
    chain w q n = (∏ i ∈ range n, w i) * q n / q 0 := by sorry

theorem pathLaw (d m q : ℕ → ℚ) (n : ℕ)
    (hq : ∀ i ≤ n, q i ≠ 0) (ht : q n = 1)
    (hm : (∏ i ∈ range n, m i) ≠ 0) :
    (∏ i ∈ range n, m i) * chain (fun i => 1 / (d i * m i)) q n =
      1 / (q 0 * ∏ i ∈ range n, d i) := by sorry

end CubicOrbitsChallenge
