module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace GreedyPeel

def degree {V : Type} (E : V → V → ℝ) (S : Finset V) (x : V) : ℝ :=
  ∑ y ∈ S, E x y

def volume {V : Type} (E : V → V → ℝ) (S W : Finset V) : ℝ :=
  ∑ x ∈ W, degree E S x

def phase (x q j : ℝ) : ℝ := (2*j*x-q)/(j*(j-1))

def maximal (k : ℝ) (q : ℕ → ℝ) (j : ℕ → ℕ) (N : ℕ) : Prop :=
  (∀ t ≤ N, (j t : ℝ) ≤ k+t) ∧ 2 ≤ k ∧ (∀ t ≤ N, (j t : ℝ)*(k+t-1) ≤ q t ∧
    q t < ((j t : ℝ)+1)*(k+t-1)) ∧
    ∀ t < N, q (t+1) = q t + 2*j t

def legal (k : ℝ) (q : ℕ → ℝ) (d : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ t < N, (d t : ℝ)*(k+t-1) ≤ q t ∧ q (t+1) = q t + 2*d t

def charge (w C d p : ℕ → ℝ) (N : ℕ) : Prop :=
  1 < w 0 ∧ 0 ≤ C 0 ∧ ∀ t < N,
    0 ≤ p t ∧ d t * (w t-1) ≤ C t ∧
    ((w (t+1) = w t+1 ∧ C (t+1) ≤ C t + 2*d t) ∨
     (w (t+1) = w t ∧ C (t+1) ≤ C t + p t))

def gain (b g : ℝ) : ℝ := g*(b-g)

end GreedyPeel
-- END SHARED DEFINITIONS

open GreedyPeel
open scoped Classical

namespace GreedyPeelChallenge

theorem insertion {V : Type} [DecidableEq V] (E : V → V → ℝ) (S W : Finset V) (v : V)
    (hn : ∀ x y, 0 ≤ E x y) (hs : ∀ x y, E x y = E y x)
    (hz : E v v = 0) (hw : W ⊆ S) (hv : v ∉ S)
    (hm : ∀ x ∈ S, degree E S v ≤ degree E (insert v S) x) :
    let d := degree E S v
    let p := degree E W v
    let C := volume E S W
    ((W.card : ℝ)-1)*d ≤ C ∧
    volume E (insert v S) W = C + p ∧
    volume E (insert v S) (insert v W) ≤ C + 2*d ∧
    volume E (insert v S) (insert v S) = volume E S S + 2*d := by sorry

theorem stepCounts (i a b j : ℕ) (hi : 1 < i) (ha : a < i) (hb : b < i) (hs : a+1 = i → b = 0)
    (hlo : j*(i-1) ≤ a*i+b) (hhi : a*i+b < (j+1)*(i-1)) :
    (j = a ∧ j < i-b) ∨ (j = a+1 ∧ i-b ≤ j ∧ j ≤ i) := by sorry

theorem domination (k : ℝ) (q r : ℕ → ℝ) (j d : ℕ → ℕ) (N : ℕ)
    (hm : maximal k q j N) (hl : legal k r d N) (he : r 0 ≤ q 0) :
    (∀ t ≤ N, r t ≤ q t) ∧ ∀ t < N, d t ≤ j t := by sorry

theorem low (k : ℝ) (q : ℕ → ℝ) (j : ℕ → ℕ) (N : ℕ)
    (hm : maximal k q j N) (hj : j 0 ≤ 1) : j N ≤ j 0 := by sorry

theorem envelope (k : ℝ) (q : ℕ → ℝ) (j : ℕ → ℕ) (N : ℕ)
    (hm : maximal k q j N) (hj : 2 ≤ j 0) :
    let a := phase (k-1) (q 0) (j 0)
    let b := phase (k+N-1) (q N) (j N)
    2 ≤ j N ∧ 0 < a ∧ a ≤ b ∧ b + 2/j N ≤ a + 2/j 0 ∧
      ((j N : ℝ)-1)*a ≤ k+N-1 ∧ k+N-1 ≤ (j N : ℝ)*(a + 2/j 0) := by sorry

theorem outside (w C d p : ℕ → ℝ) (N : ℕ) (hc : charge w C d p N) :
    let B := (C 0 + ∑ t ∈ range N, p t)/(w 0*(w 0-1))
    C N ≤ w N*(w N-1)*B ∧ ∀ t < N, d t ≤ w N*B := by sorry

theorem restart (m s w C b p : ℝ) (hm : 0 < m) (hs : 0 ≤ s)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hw : w = m-s) (hw' : m ≤ 2*w)
    (hw'' : m ≤ 3*(w-1)) (hc : C ≤ m*(m-1)*b+2*m) :
    (C+p)/(w*(w-1)) ≤ b + (12*m + 12*m*s*b + 6*p)/m^2 := by sorry

theorem cap (k D : ℕ) (a : ℕ → ℝ) (ha : ∀ i < k, a i ≤ min (i : ℝ) D)
    (hD : D ≤ k) :
    let v := (k : ℝ)*D-(D : ℝ)*(D+1)/2
    (∑ i ∈ range k, min (i : ℝ) D) = v ∧ (∑ i ∈ range k, a i) ≤ v := by sorry

theorem interval (h t b : ℝ) (hh : 1 ≤ h) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let z := (h+1)*(h+2*t)/(h+t)
    gain b (h+t)/z ≤ max (gain b h/(h+1)) (gain b (h+1)/(h+2)) := by sorry

theorem threshold (h b : ℝ) (hh : 1 ≤ h) :
    gain b h/(h+1) ≤ gain b (h+1)/(h+2) ↔ h^2+3*h+1 ≤ b := by sorry

end GreedyPeelChallenge
