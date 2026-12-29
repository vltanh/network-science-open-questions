module

public import FiberBound.Extremes

public section
open Finset
open FiberBound
open scoped Classical

namespace FiberBoundChallenge

theorem piece (k m c x f : ℕ) (u : ℝ) (hk : 2 ≤ k)
    (hu : 0 ≤ u) (hu' : u < 1) (h : admissible k m c x f) :
    load k u c x f ≤ budget k u m ∧ (x = 0 → load k u c x f < budget k u m) := by
  exact FiberBound.piece k m c x f u hk hu hu' h

theorem projected {I : Type} (S : Finset I) (k : ℕ) (u : ℝ)
    (m c x f : I → ℕ) (hk : 2 ≤ k) (hu : 0 ≤ u) (hu' : u < 1)
    (ha : ∀ i ∈ S, admissible k (m i) (c i) (x i) (f i))
    (hr : ∃ i ∈ S, x i = 0)
    (hf : ∑ i ∈ S, (f i : ℝ) = ∑ i ∈ S, if x i = k then (1:ℝ) else 0) :
    ∑ i ∈ S, (x i : ℝ) * c i < ∑ i ∈ S, budget k u (m i) := by
  exact FiberBound.projected S k u m c x f hk hu hu' ha hr hf

theorem singleBudget (k m : ℕ) (hk : 2 ≤ k) (hm : m ≤ k+1) :
    budget k ((k:ℝ)^2/(k^2+1)) m ≤ single k * m := by
  exact FiberBound.singleBudget k m hk hm

theorem singleBall (k : ℝ) (hk : 2 ≤ k) :
    Filter.Tendsto (fun n : ℕ => k^2*(k*n+1)/((k^2+1)*n+2*k))
      Filter.atTop (nhds (single k)) := by
  exact FiberBound.singleBall k hk

theorem partition {I : Type} (S : Finset I) (k : ℕ) (m : I → ℕ)
    (hk : 2 ≤ k) (hm : ∀ i ∈ S, 0 < m i) (ht : ∑ i ∈ S, m i = k+1) :
    ∑ i ∈ S, budget k ((k:ℝ)/(k+1)) (m i) ≤ packed k := by
  exact FiberBound.partition S k m hk hm ht

theorem transport {G : Type} [Group G] (F : G → G → ℝ)
    (hi : ∀ a x y, F (a*x) (a*y) = F x y) :
    ∑' x, F 1 x = ∑' x, F x 1 := by
  exact FiberBound.transport F hi

theorem cuts (k e : ℝ) (hk : 2 ≤ k) :
    2/(k+1) * (2/(k+1)*k^2*(1-e) + (1-2/(k+1))*k*(k+1)) =
      2*packed k/(k+1) - 4*k^2*e/(k+1)^2 := by
  exact FiberBound.cuts k e hk

theorem separation (k : ℝ) (hk : 2 ≤ k) :
    2*single k - 2*packed k/(k+1) =
      2*k*(k-1)^2/((k+1)^2*(k^2+1)) ∧
    2*packed k/(k+1) < 2*single k ∧ 2*single k < k^2 := by
  exact FiberBound.separation k hk

end FiberBoundChallenge
