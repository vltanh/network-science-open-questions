module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Broom

/-- A forest attached to a parent of weight p, with k children, m deeper
vertices and respective weight sums a (children) and s (deeper vertices). -/
inductive Forest (x : ℝ) : ℝ → ℕ → ℕ → ℝ → ℝ → Prop
  | nil {p} (hp : 0 ≤ p) : Forest x p 0 0 0 0
  | cons {p y a b s t : ℝ} {i j k m : ℕ}
      (hp : 0 ≤ p) (hy : 0 ≤ y) (edge : p + b ≤ x * y)
      (branch : Forest x y i j b t) (rest : Forest x p k m a s) :
      Forest x p (k+1) (i+j+m) (y+a) (b+t+s)

def SubAdd (f : ℕ → ℝ) := ∀ i j, f (i+j) ≤ f i + f j

structure Profile (x : ℝ) (r h : ℕ → ℝ) : Prop where
  rz : r 0 = 0
  hz : h 0 = 0
  rp : ∀ i, 0 ≤ r i
  hp : ∀ i, 0 ≤ h i
  rs : SubAdd r
  hs : SubAdd h
  step : ∀ i, r (i+1) * (x - r i) = 1
  mass : ∀ i, h (i+1) = r (i+1) * (1 + h i)

def gain (r : ℕ → ℝ) (i : ℕ) := r (i+1) - r 1

def tail (r h : ℕ → ℝ) (i : ℕ) := r (i+1) * h i

end Broom
-- END SHARED DEFINITIONS

open Broom
open scoped Classical

namespace BroomChallenge

theorem tree (x : ℝ) (r h : ℕ → ℝ) (H : Profile x r h)
    (p a s : ℝ) (k m : ℕ) (F : Forest x p k m a s) :
    r (k+m) * p ≤ a ∧ h (k+m) * p ≤ a+s := by sorry

theorem merge (f : ℕ → ℝ) (hz : f 0 = 0)
    (hd : Antitone (fun i => f (i+1) - f i)) : SubAdd f := by sorry

theorem costs (x : ℝ) (r h c : ℕ → ℝ) (H : Profile x r h)
    (hr : Antitone (fun i => gain r (i+1) - gain r i))
    (hc : SubAdd c) (hz : c 0 = 0) (he : ∀ i, c i ≤ tail r h i)
    (p a s : ℝ) (k m : ℕ) (F : Forest x p k m a s) :
    (k * r 1 + gain r m) * p ≤ a ∧ c m * p ≤ s := by sorry

theorem slope (q z l v : ℝ) (hq : 0 < q) (hu : q ≤ 51/100)
    (hz : 0 < z) (hb : z ≤ q^2) (hl : 3 ≤ l)
    (hroot : 2*q-1 ≤ z^2*q^2)
    (hv : l*z*q^2 - (2*q-1)/(1-q)^2 ≤ (1-q^2)*v) : 0 < v := by sorry

theorem limitCost (q : ℝ) (hq : 0 < q) (hu : q < 1) :
    1 + (q + 1/q) + q^2/(1-q) = 4 + (2*q-1)^2/(q*(1-q)) := by sorry

end BroomChallenge
