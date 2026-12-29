module

public import EdgeOrders.Comparison

public section
open Finset
open EdgeOrders
open scoped Classical

namespace EdgeOrdersChallenge

theorem tangent (x z : ℝ) (hx : x < 1) (hz : z < 1) :
    -Real.log (1-z) + (x-z)/(1-z) ≤ -Real.log (1-x) := by
  exact EdgeOrders.tangent x z hx hz

theorem logAverage {V : Type} [Fintype V] (r x : V → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1)
    (hx : ∀ i, 0 < x i) (ha : 0 < ∑ i, r i * x i) :
    ∑ i, r i * Real.log (x i) ≤ Real.log (∑ i, r i * x i) := by
  exact EdgeOrders.logAverage r x hr hs hx ha

theorem expansion (p z x y : ℝ) :
    (1-p-z)*(p+x)*(p+y) =
      (1-p)*p^2 + ((1-p)*p*(x+y)-z*p^2)
        + (1-p)*x*y - p*z*(x+y) - z*x*y := by
  exact EdgeOrders.expansion p z x y

theorem absorption (R C L a : ℝ)
    (h : R^2 ≤ C*L + C*L*a*R^2) (ha : C*L*a ≤ 1/2) :
    R^2 ≤ 2*C*L := by
  exact EdgeOrders.absorption R C L a h ha

theorem difference {V : Type} [Fintype V] (σ τ : Equiv.Perm V) (w F : V → ℝ)
    (hs : ∀ x, F (σ x) = -F x) (ht : ∀ x, F (τ x) = -F x) :
    ∑ x, F x * mixed σ τ w x = 4 * ∑ x, F x * w x := by
  exact EdgeOrders.difference σ τ w F hs ht

theorem cross (k11 k12 k21 k22 u v w : ℝ) :
    let h := k11 + u + v + w
    let h₁ := k21 + v + w
    let h₂ := k12 + u + w
    let h₃ := k22 + w
    h - h₁ - h₂ + h₃ = k11 - k12 - k21 + k22 := by
  exact EdgeOrders.cross k11 k12 k21 k22 u v w

theorem constantMatch (n d : ℝ) (hn : 0 < n) (hd : 0 < d) :
    let m := n*d/2
    let a := (d-1)/m
    let W := m*(d-1)
    d^2/(12*n) - a^2*W/24 = (3*d^2-3*d+1)/(12*n*d) := by
  exact EdgeOrders.constantMatch n d hn hd

theorem success {V : Type} [Fintype V] (p q : V → ℝ) (c : ℝ)
    (hq : mass q univ = 1) (h : ∀ x, c*q x ≤ p x) :
    c ≤ mass p univ := by
  exact EdgeOrders.success p q c hq h

theorem restart {V : Type} [Fintype V] (p q : V → ℝ) (c : ℝ)
    (hc : 0 < c) (hq : mass q univ = 1) (hp : mass p univ ≤ 1)
    (hn : ∀ x, 0 ≤ q x) (h : ∀ x, c*q x ≤ p x)
    (A : Finset V) : |mass p A / mass p univ - mass q A| ≤ 1-c := by
  exact EdgeOrders.restart p q c hc hq hp hn h A

end EdgeOrdersChallenge
