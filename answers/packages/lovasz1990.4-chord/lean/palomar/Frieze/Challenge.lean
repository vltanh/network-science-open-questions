module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Frieze

abbrev Vec := ℕ → ℝ

def mass2 (n : ℕ) (x : Vec) := ∑ i ∈ range n, x i ^ 2

def prodSum (n : ℕ) (x y : Vec) := ∑ i ∈ range n, x i * y i

def leftVal (x : Vec) (i : ℕ) := if i = 0 then 0 else x (i-1)

def trim (n : ℕ) (x : Vec) (i : ℕ) := if i < n then x i else 0

def hop (n : ℕ) (x : Vec) (i : ℕ) := leftVal x i + trim n x (i+1)

def bd (n : ℕ) (x : Vec) (i : ℕ) := trim n x i - leftVal x i

def jump (x : Vec) (i : ℕ) := x i - x (i+1)

def Ground (n : ℕ) (c : ℝ) (w : Vec) :=
  ∀ i < n, 0 < w i ∧ hop n w i ≤ c * w i

def IsGap {X : Type} (V E : X → ℝ) (g : ℝ) :=
  (∀ f, g * V f ≤ E f) ∧ ∃ f, 0 < V f ∧ E f = g * V f

def stepA (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(5*p 0+p 1+p 2+p 3)/8, (p 0+7*p 1)/8, (p 0+7*p 2)/8, (p 0+7*p 3)/8]

def stepF (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let a := (p 0+p 1+p 2)/6
  let b := (p 0+p 3)/4
  ![a+b, a+p 1/2, a+p 2/2, b+p 3/2]

def tv (p : Fin 4 → ℝ) :=
  (|p 0-1/4| + |p 1-1/4| + |p 2-1/4| + |p 3-1/4|)/2

end Frieze
-- END SHARED DEFINITIONS

open Frieze
open scoped Classical

namespace FriezeChallenge

theorem parts (n : ℕ) (x y : Vec) :
    prodSum (n+1) x (bd n y) = prodSum n (jump x) y := by sorry

theorem dirichlet {n : ℕ} {c : ℝ} {w : Vec} (hw : Ground n c w) (y : Vec) :
    (2-c) * mass2 n y ≤ mass2 (n+1) (bd n y) ∧
    mass2 (n+1) (bd n y) ≤ (2+c) * mass2 n y := by sorry

theorem chord {n : ℕ} {c : ℝ} {w : Vec} (hw : Ground n c w)
    (hc : 0 ≤ c) (hc' : c < 2) (x y : Vec) (h : ∀ i ≤ n, x i = bd n y i) :
    (2-c) * mass2 (n+1) x ≤ mass2 n (jump x) ∧
    mass2 n (jump x) ≤ (2+c) * mass2 (n+1) x := by sorry

theorem aggregate {I : Type} [Fintype I] (n : I → ℕ) (x y w : I → Vec)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 2) (hw : ∀ i, Ground (n i) c (w i))
    (h : ∀ i j, j ≤ n i → x i j = bd (n i) (y i) j) :
    (2-c) * (∑ i, mass2 (n i+1) (x i)) ≤ ∑ i, mass2 (n i) (jump (x i)) ∧
    (∑ i, mass2 (n i) (jump (x i))) ≤ (2+c) * (∑ i, mass2 (n i+1) (x i)) := by sorry

theorem sine {m n : ℕ} (hm : 2 ≤ m) (hn : n+1 ≤ m) :
    Ground n (2 * Real.cos (Real.pi / m))
      (fun i => Real.sin (((i : ℝ)+1) * (Real.pi / m))) := by sorry

theorem optimal {I : Type} [Fintype I] {m : ℕ} (hm : 2 ≤ m)
    (n : I → ℕ) (x : I → Vec) (hn : ∀ i, n i+1 ≤ m)
    (hz : ∀ i, ∑ j ∈ range (n i+1), x i j = 0) :
    let c := 2 * Real.cos (Real.pi / m)
    0 ≤ c ∧ c < 2 ∧
    (2-c) * (∑ i, mass2 (n i+1) (x i)) ≤ ∑ i, mass2 (n i) (jump (x i)) ∧
    (∑ i, mass2 (n i) (jump (x i))) ≤ (2+c) * (∑ i, mass2 (n i+1) (x i)) := by sorry

theorem comparison {X : Type} {V A F : X → ℝ} {a b c : ℝ}
    (ha : IsGap V A a) (hb : IsGap V F b) (hc' : c < 2)
    (h : ∀ f, (2-c) * F f ≤ 4 * A f ∧ 4 * A f ≤ (2+c) * F f) :
    (2-c) * b ≤ 4 * a ∧ 4 * a ≤ (2+c) * b := by sorry

theorem copies {I : Type} [Fintype I] (r e : I → ℝ) {S C E : ℝ} (hc : 0 ≤ C)
    (he : ∑ i, e i ≤ E) (h : ∀ i, S + r i ≤ C * e i) :
    Fintype.card I * S + (∑ i, r i) ≤ C * E := by sorry

theorem splitSquare {m : ℝ} (hm : 0 < m) (x y : ℝ) :
    m * (x+y)^2 ≤ (m+1) * x^2 + m * (m+1) * y^2 := by sorry

theorem chamber {m k W C E S D V : ℝ} (hm : 2 ≤ m) (hk : 0 < k)
    (hw : 0 < W) (he : 0 ≤ E)
    (hsize : 4*m*(m+1)*C ≤ k) (hmass : 2*m*(m-1)*(m+1)*C ≤ W)
    (hs : k*S ≤ C*E)
    (hd : m*(m-1)*D ≤ (m+1)*E + 4*m*(m+1)*S)
    (hv : 2*m*V ≤ (m+1)*W*D + 2*m*(m+1)*C*E) :
    2*m^2*(m-1)*V ≤ W*((m+1)*(m+2)+m)*E := by sorry

theorem sharpness {X : Type} {V A F : X → ℝ} {a b W m : ℝ} (hm : 2 ≤ m)
    (hw : 0 < W) (ha : IsGap V A a) (hb : IsGap V F b)
    (h : ∀ f, 2*m^2*(m-1)*V f ≤ W*((m+1)*(m+2)+m)*A f)
    (p : X) (hv : 0 < V p) (hp : W * F p ≤ 2*m*V p) :
    m*(m-1)*b ≤ ((m+1)*(m+2)+m)*a := by sorry

theorem reversal :
    let p : Fin 4 → ℝ := ![1,0,0,0]
    tv (stepA^[5] p) = 3/128 ∧ tv (stepF^[5] p) = 7/216 := by sorry

end FriezeChallenge
