module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace FiberBound

/-- Allowed sizes, child and parent incidences and outgoing counts. -/
def admissible (k m c x f : ℕ) : Prop :=
  (1 ≤ m ∧ m ≤ k ∧ c ≤ m ∧ x ≤ k ∧ f ≤ 1 ∧ (c = m → f = 0)) ∨
  (m = k+1 ∧ c = k ∧ x ≤ k ∧ f ≤ k) ∨
  (m = k+1 ∧ c = 0 ∧ x = 0 ∧ f ≤ k+1)

/-- Contribution of a fiber piece with the charge on tree edges included. -/
def load (k : ℕ) (u : ℝ) (c x f : ℕ) : ℝ :=
  (x:ℝ) * c + u * f - if x = k then u else 0

/-- Amount available to the piece, including its share of the edge budget. -/
def budget (k : ℕ) (u : ℝ) (m : ℕ) : ℝ :=
  if m = k+1 then (k:ℝ)^2 + (k-1:ℝ) * u else (k:ℝ)*m - u

def single (k : ℝ) : ℝ := k^3 / (k^2+1)

def packed (k : ℝ) : ℝ := k*(k+1) - 2*k/(k+1)

end FiberBound
-- END SHARED DEFINITIONS

open FiberBound
open scoped Classical

namespace FiberBoundChallenge

theorem piece (k m c x f : ℕ) (u : ℝ) (hk : 2 ≤ k)
    (hu : 0 ≤ u) (hu' : u < 1) (h : admissible k m c x f) :
    load k u c x f ≤ budget k u m ∧ (x = 0 → load k u c x f < budget k u m) := by sorry

theorem projected {I : Type} (S : Finset I) (k : ℕ) (u : ℝ)
    (m c x f : I → ℕ) (hk : 2 ≤ k) (hu : 0 ≤ u) (hu' : u < 1)
    (ha : ∀ i ∈ S, admissible k (m i) (c i) (x i) (f i))
    (hr : ∃ i ∈ S, x i = 0)
    (hf : ∑ i ∈ S, (f i : ℝ) = ∑ i ∈ S, if x i = k then (1:ℝ) else 0) :
    ∑ i ∈ S, (x i : ℝ) * c i < ∑ i ∈ S, budget k u (m i) := by sorry

theorem singleBudget (k m : ℕ) (hk : 2 ≤ k) (hm : m ≤ k+1) :
    budget k ((k:ℝ)^2/(k^2+1)) m ≤ single k * m := by sorry

theorem singleBall (k : ℝ) (hk : 2 ≤ k) :
    Filter.Tendsto (fun n : ℕ => k^2*(k*n+1)/((k^2+1)*n+2*k))
      Filter.atTop (nhds (single k)) := by sorry

theorem partition {I : Type} (S : Finset I) (k : ℕ) (m : I → ℕ)
    (hk : 2 ≤ k) (hm : ∀ i ∈ S, 0 < m i) (ht : ∑ i ∈ S, m i = k+1) :
    ∑ i ∈ S, budget k ((k:ℝ)/(k+1)) (m i) ≤ packed k := by sorry

theorem transport {G : Type} [Group G] (F : G → G → ℝ)
    (hi : ∀ a x y, F (a*x) (a*y) = F x y) :
    ∑' x, F 1 x = ∑' x, F x 1 := by sorry

theorem cuts (k e : ℝ) (hk : 2 ≤ k) :
    2/(k+1) * (2/(k+1)*k^2*(1-e) + (1-2/(k+1))*k*(k+1)) =
      2*packed k/(k+1) - 4*k^2*e/(k+1)^2 := by sorry

theorem separation (k : ℝ) (hk : 2 ≤ k) :
    2*single k - 2*packed k/(k+1) =
      2*k*(k-1)^2/((k+1)^2*(k^2+1)) ∧
    2*packed k/(k+1) < 2*single k ∧ 2*single k < k^2 := by sorry

end FiberBoundChallenge
