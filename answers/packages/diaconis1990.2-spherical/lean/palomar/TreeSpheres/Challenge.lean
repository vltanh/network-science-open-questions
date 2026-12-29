module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TreeSpheres

def pol (p q x u v : ℝ) : ℕ → ℝ
  | 0 => u
  | 1 => v
  | n+2 => (x * pol p q x u v (n+1) - q * pol p q x u v n) / p

def sphere (p q x : ℝ) := pol p q x 1 x

def B (p q x : ℝ) := pol p q x 1 (x / p)

def defect (p q x : ℝ) (d : ℕ) :=
  x * sphere p q x d - sphere p q x (d-1)

def ret (p q : ℝ) (d : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | n+1, 0 => ret p q d n 1
  | n+1, i+1 => if i+1 = d then ret p q d n i else
      p * ret p q d n (i+2) + q * ret p q d n i

def pass (p q x : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => p / (x - q * pass p q x i)

def clock (p q x : ℝ) (d : ℕ) :=
  2 / (x+1) * (B p q 1 (d-1) / B p q x (d-1))

def survive (r p q : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, 0 => r * survive r p q n 0 + (1-r)*q * survive r p q n 1
  | n+1, k+1 => r * survive r p q n (k+1) +
      (1-r)*p * survive r p q n k + (1-r)*q * survive r p q n (k+2)

def discrepancy (Z : ℝ) (events : Set (ℝ × ℝ)) :=
  sSup ((fun z : ℝ × ℝ => |z.1 / Z - (z.1 + z.2)|) '' events)

end TreeSpheres
-- END SHARED DEFINITIONS

open TreeSpheres
open scoped Classical

namespace TreeSpheresChallenge

theorem leaf (p q x : ℝ) (hp : p ≠ 0) (hs : p+q = 1) (n : ℕ) :
    defect p q x (n+1) = (x^2-1) * B p q x n := by sorry

theorem sine (p q t θ : ℝ) (hp : p ≠ 0) (hq : q = p*t^2) (n : ℕ) :
    B p q (2*p*t*Real.cos θ) n * Real.sin θ =
    t^n * Real.sin (((n:ℝ)+1)*θ) := by sorry

theorem roots (p q t θ : ℝ) (hp : p ≠ 0) (hs : p+q = 1)
    (hq : q = p*t^2) (ht : t ≠ 0) (hθ : Real.sin θ ≠ 0) (n : ℕ) :
    defect p q (2*p*t*Real.cos θ) (n+1) = 0 ↔
      (2*p*t*Real.cos θ)^2 = 1 ∨ Real.sin (((n:ℝ)+1)*θ) = 0 := by sorry

theorem first (p q : ℝ) (d i n : ℕ) (h : n ≤ i) (hi : i < d ∨ d = 0) :
    ret p q d n i = if n = i then q^i else 0 := by sorry

theorem agree (p q : ℝ) (d i n : ℕ) (hi : i ≤ d) (hn : n+i < 2*d) :
    ret p q d n i = ret p q 0 n i := by sorry

theorem front (p q : ℝ) (hs : p+q = 1) (d i j : ℕ) (hi : 0 < i) (hd : i+j = d) :
    ret p q d (d+j) i - ret p q 0 (d+j) i = p^(j+1)*q^(d-1) := by sorry

theorem sharp (p q : ℝ) (hs : p+q = 1) (d : ℕ) (hd : 0 < d) :
    ret p q d (2*d) 0 - ret p q 0 (2*d) 0 = p^d*q^(d-1) := by sorry

theorem positiveB (p q x : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hs : p+q = 1) (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ B p q x n ∧ B p q x n ≤ B p q x (n+1) := by sorry

theorem passage (p q x : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hs : p+q = 1) (hx : 1 ≤ x) (i : ℕ) :
    pass p q x (i+1) = B p q x i / B p q x (i+1) := by sorry

theorem increment (p q x : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hs : p+q = 1) (hx : 1 ≤ x) (i : ℕ) :
    clock p q x (i+2) =
      clock p q x (i+1) * (pass p q x (i+1) / pass p q 1 (i+1)) := by sorry

theorem normalization (p q a : ℝ) (hp : p ≠ 0) (hs : p+q = 1)
    (ha : q = p*a) (n : ℕ) :
    (1-a) * B p q 1 n = 1-a^(n+1) := by sorry

theorem block (p q a : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hs : p+q = 1) (ha : q = p*a) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (n k : ℕ) :
    (∏ j ∈ range k, pass p q 1 (n+1+j)) = (1-a^(n+1))/(1-a^(n+1+k)) := by sorry

theorem exponential (r p q b R : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 1 ≤ b)
    (hR : R*b = r*b + (1-r)*(p+q*b^2)) (n k : ℕ) :
    survive r p q n k ≤ b^k * R^n := by sorry

theorem geometric (R : ℝ) (hR : 0 ≤ R) (hR' : R < 1) (d k : ℕ) :
    (∑ j ∈ range k, R^(2*(d+j))) ≤ R^(2*d)/(1-R^2) := by sorry

theorem eventGap (Z u v : ℝ) (hZ : 0 < Z) (hu : 0 ≤ u) (hu' : u ≤ Z)
    (hv : 0 ≤ v) (hv' : v ≤ 1-Z) :
    |u/Z-(u+v)| ≤ 1-Z := by sorry

theorem variation (Z ε : ℝ) (hZ : 0 < Z) (events : Set (ℝ × ℝ))
    (h : ∀ z ∈ events, 0 ≤ z.1 ∧ z.1 ≤ Z ∧ 0 ≤ z.2 ∧ z.2 ≤ 1-Z)
    (w : ∃ u, (u,0) ∈ events ∧ 1-ε ≤ u) :
    (1-Z)*(1-ε) ≤ discrepancy Z events ∧ discrepancy Z events ≤ 1-Z := by sorry

end TreeSpheresChallenge
