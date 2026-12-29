module

public import Midpoint.Counts

public section
open Finset
open Midpoint
open scoped Classical

namespace MidpointChallenge

theorem exposed {X I : Type} [Fintype X] [Fintype I]
    {a : X → I → ℤ} {u : X → Dir I → X}
    (hr : Rule a u) (ha : ∃ x, active u x) :
    ∃ v, active u v ∧ ∀ x e, u x e = v → x = v := by
  exact Midpoint.exposed hr ha

theorem attrition {X I : Type} [Fintype X] [Fintype I]
    {a : X → I → ℤ} {u : X → Dir I → X}
    (hr : Rule a u) (ha : ∃ x, active u x) :
    ∃ v, count u v v < Fintype.card (Dir I) ∧
      ∀ h t (p : X → ℕ), (traffic u h)^[t] p v = (h + count u v v)^t * p v := by
  exact Midpoint.attrition hr ha

theorem stationary {X I : Type} [Fintype X] [Fintype I]
    {a : X → I → ℤ} {u : X → Dir I → X} (hr : Rule a u) (h : ℕ) :
    Flat u h ↔ ∀ x e, u x e = x := by
  exact Midpoint.stationary hr h

theorem apex {I : Type} [Nontrivial I] {L : ℕ} {x y z : I → ℕ}
    (hz : cone L z) (e : I) (h : ∀ j, j ≠ e → z j = x j)
    (mid : ∀ j, 2*y j = x j + z j) :
    y = 0 ↔ x = 0 := by
  exact Midpoint.apex hz e h mid

theorem joins {I : Type} [Fintype I] {L : ℕ} (x : I → ℕ) (h : cone L x) :
    Relation.ReflTransGen (descent L) x 0 := by
  exact Midpoint.joins x h

theorem sandwich {I : Type} {L : ℕ} (x : I → ℕ)
    (lo : ∀ i, 2*L ≤ 3*x i) (hi : ∀ i, 3*x i ≤ 4*L) :
    cone L x := by
  exact Midpoint.sandwich x lo hi

theorem trap (r : ℝ) (t : ℕ) :
    (inward r)^[t] ![0,1,0] = ![0,1,0] := by
  exact Midpoint.trap r t

theorem reference (a b : ℝ) (t : ℕ) :
    adjacent^[t] (mode a b 0) = mode a b t := by
  exact Midpoint.reference a b t

theorem rounding (q x : ℕ) (hx : x < q) :
    ((x+1)-(x+1)/2 = 1+digit q x 0) ∧
    ((x+1)+(q-x)/2 = 1+digit q x 1) ∧
    (x-(x+1)/2 = digit q x 0) ∧
    (x+(q-x)/2 = digit q x 1) ∧
    digit q x 0 < q ∧ digit q x 1 < q := by
  exact Midpoint.rounding q x hx

theorem coding (q x t b : ℕ) (hb : b < 2^t) :
    chain q x t b = (x+q*b)/(2^t) := by
  exact Midpoint.coding q x t b hb

theorem fibres (q j c : ℕ) (hj : j < q) (hc : c < 2) :
    ∃! z : ℕ × ℕ, z.1 < q ∧ z.2 < 2 ∧
      digit q z.1 z.2 = j ∧ (z.1 + q*z.2) % 2 = c := by
  exact Midpoint.fibres q j c hj hc

theorem tally (q x N j : ℕ) (hx : x < q) (hN : 0 < N) (hj : j < q) :
    cuts q x N (j+1) = cuts q x N j + bins q x N j ∧
      (bins q x N j = N/q ∨ bins q x N j = N/q+1) := by
  exact Midpoint.tally q x N j hx hN hj

theorem profile (q x N : ℕ) (hx : x < q) (hN : 0 < N) :
    (∑ j ∈ range q, |(q : ℤ) * bins q x N j - N|) =
      (2 : ℤ) * (N % q : ℕ) * ((q : ℤ) - (N % q : ℕ)) := by
  exact Midpoint.profile q x N hx hN

theorem lastBin (q N : ℕ) (hq : 0 < q) (hN : 0 < N) :
    bins q (q-1) N (q-1) = N/q + if N % q = 0 then 0 else 1 := by
  exact Midpoint.lastBin q N hq hN

theorem endpointChange (q N : ℕ) (hq : 0 < q) (hN : 0 < N) :
    let c : ℤ := bins q (q-1) N (q-1)
    (q : ℤ) + |(q : ℤ) * (c-1) - N| - |(q : ℤ) * c - N| =
      if N % q = 0 then 2 * (q : ℤ) else 2 * ((N % q : ℕ) : ℤ) := by
  exact Midpoint.endpointChange q N hq hN

end MidpointChallenge
