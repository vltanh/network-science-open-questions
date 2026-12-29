module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
namespace ShortDetour

def cost {E : Type} (X : E → ℝ) (P : List E) := (P.map X).sum

def forced {E : Type} (paths : E → Set (List E)) (X : E → ℝ) (q : ℝ) (e : E) :=
  ∀ P ∈ paths e, q * X e < cost X P

def short {E : Type} (X : E → ℝ) (b : ℝ) (P : List E) :=
  ∀ i ∈ P, X i ≤ b

def keep {E : Type} (paths : E → Set (List E)) (X : E → ℝ) (q b : ℝ) (e : E) :=
  X e ≤ b ∨ ∀ P ∈ paths e, short X b P → q * X e < cost X P

def works {E : Type} (paths : E → Set (List E)) (W : E → ℝ) (t : ℝ) (H : E → Prop) :=
  ∀ e, H e ∨ ∃ P ∈ paths e, (∀ i ∈ P, H i) ∧ cost W P ≤ t * W e

end ShortDetour
-- END SHARED DEFINITIONS

open ShortDetour
open scoped Classical

namespace ShortDetourChallenge

theorem costs {E : Type} (X W : E → ℝ) (a b : ℝ)
    (ha : ∀ i, a * X i ≤ W i) (hb : ∀ i, W i ≤ b * X i) (P : List E) :
    a * cost X P ≤ cost W P ∧ cost W P ≤ b * cost X P := by sorry

theorem necessity {E : Type} (paths : E → Set (List E)) (X W : E → ℝ) (a b t q : ℝ)
    (ha : ∀ i, a * X i ≤ W i) (hb : ∀ i, W i ≤ b * X i)
    (hp : 0 < a) (ht : 0 ≤ t) (hq : a*q = t*b)
    (H : E → Prop) (hw : works paths W t H) (e : E) (hf : forced paths X q e) :
    H e := by sorry

theorem construction {E : Type} (paths : E → Set (List E)) (X W : E → ℝ) (a b t q z : ℝ)
    (ha : ∀ i, a * X i ≤ W i) (hb : ∀ i, W i ≤ b * X i)
    (hp : 0 ≤ b) (ht : 0 ≤ t) (hq : b*q = t*a) :
    works paths W t (keep paths X q z) := by sorry

theorem excess {E : Type} (paths : E → Set (List E)) (X : E → ℝ) (q z : ℝ)
    (e : E) (hk : keep paths X q z e) (hf : ¬ forced paths X q e) :
    X e ≤ z ∨ ∃ P ∈ paths e, cost X P ≤ q * X e ∧ ¬ short X z P := by sorry

theorem witness {E : Type} (paths : E → Set (List E)) (X : E → ℝ) (q z T : ℝ)
    (e : E) (hk : keep paths X q z e) (hf : ¬ forced paths X q e)
    (hz : z < X e) (hd : ∃ P ∈ paths e, cost X P ≤ T) :
    ∃ P ∈ paths e, cost X P ≤ T ∧ ¬ short X z P := by sorry

theorem clock (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    1 ≤ (1-x) * Real.exp (x+2*x^2) := by sorry

theorem simplex (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    (∑ j ∈ range N, ((j:ℝ)+1) * x^j / (j.factorial:ℝ)) ≤
      (x+1)*Real.exp x := by sorry

theorem split (L x q : ℝ) (hq : 0 < q) (K : ℝ)
    (h : |q*x-L| ≤ K) : |x - L/q| ≤ K/q := by sorry

theorem truncation {ι : Type} (s : Finset ι) (f g : ι → ℝ) (L q K : ℝ)
    (hq : 0 < q) (h : ∀ i ∈ s, |q*f i-L| ≤ K) :
    |(∑ i ∈ s, f i*g i) - L/q*(∑ i ∈ s, g i)| ≤ K/q*(∑ i ∈ s, |g i|) := by sorry

theorem variance (n A B C : ℝ) (hn : 0 < n) :
    (n^2*A/n + n^3*B/n^2 + n^4*C/n^2)/n^2 = A/n + B/n + C := by sorry

theorem cycles {E C : Type} (d : Finset E) (u : Finset C) (f : E → C)
    (hv : ∀ e ∈ d, f e ∈ u) (hi : ∀ e ∈ d, ∀ i ∈ d, f e = f i → e = i) :
    d.card ≤ u.card := by sorry

end ShortDetourChallenge
