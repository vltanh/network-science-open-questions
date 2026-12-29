module

public import SwapEnergy.Trial

public section
open Finset
open SwapEnergy
open scoped Classical

namespace SwapEnergyChallenge

theorem correlation {V : Type} [Fintype V] (f : Config V → ℝ) (w i j : V) :
    2 * (∑ x, diff f w i x * diff f w j x) =
      energy f w i + energy f w j - energy f i j +
        (if i = j then 2 * energy f w i else 0) := by
  exact SwapEnergy.correlation f w i j

theorem square {V : Type} [Fintype V] (f : Config V → ℝ) (w : V) (a : V → ℝ)
    (q : ℝ) (hf : UnitMass f) :
    2 * (2*q - ∑ i, a i) * row a (energy f w) + pair (energy f) a a ≤
      2 * q^2 + 2 * row (fun i => a i ^ 2) (energy f w) := by
  exact SwapEnergy.square f w a q hf

theorem star {V : Type} [Fintype V] (f : Config V → ℝ) (w : V) (a : V → ℝ)
    (c : ℝ) (hf : UnitMass f) (hc : 0 < c) (hn : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ≤ c) :
    row a (energy f w) ≤ (∑ i, a i) + c := by
  exact SwapEnergy.star f w a c hf hc hn ha

theorem triple {V : Type} [Fintype V] (f : Config V → ℝ) (G : V → V → ℝ)
    (d c : ℝ) (hf : UnitMass f) (hd : 3 ≤ d) (hc : 0 ≤ c)
    (hg : Regular G d) (hb : Bound G c) :
    (∑ w, pair (energy f) (G w) (paths G w)) ≤
      Fintype.card V * (d^3 + d + c*(d-1)) := by
  exact SwapEnergy.triple f G d c hf hd hc hg hb

theorem deficit {V : Type} [Fintype V] (f : Config V → ℝ) (G : V → V → ℝ)
    (d c : ℝ) (hf : UnitMass f) (hd : 3 ≤ d) (hc : 0 ≤ c)
    (hg : Regular G d) (hb : Bound G c) :
    factor d * total G (energy f) ≤
      Fintype.card V * ((d+1)*factor d - saving d c) := by
  exact SwapEnergy.deficit f G d c hf hd hc hg hb

theorem exclusion {V : Type} [Fintype V] (f : Config V → ℝ) (G : V → V → ℝ)
    (d c r β : ℝ) (hf : UnitMass f) (hd : 3 ≤ d) (hc : 0 ≤ c)
    (hg : Regular G d) (hb : Bound G c) (hm : Mode f G d r β) :
    Fintype.card V * saving d c - (Fintype.card V * (d+1) - 2*r*d) * factor d ≤
      2*r*d*factor d*β := by
  exact SwapEnergy.exclusion f G d c r β hf hd hc hg hb hm

theorem matching {V : Type} [Fintype V] (A : V → V → ℝ) (u j : V → ℝ)
    (m d t : ℝ) (hd : 1 ≤ d) (ht : 0 ≤ t) (h : Trial A u j m d t) :
    m * (1+t)^2 ≤ (1+(2*d-1)*t^2) * (∑ x, ∑ y, A x y * (u x + u y)^2) := by
  exact SwapEnergy.matching A u j m d t hd ht h

end SwapEnergyChallenge
