module

public import TreeDemand.Transfer

public section
open Finset
open TreeDemand
open scoped Classical

namespace TreeDemandChallenge

theorem localPrice (u x y v : Label) :
    34 ≤ price terminal pairCost u x y v + 2 * reward u v := by
  exact TreeDemand.localPrice u x y v

theorem attain (u v : Label) :
    price terminal pairCost (bit u) (leftAux u v) (rightAux u v) (bit v) + 2 * reward u v = 34 ∧
    reward u v + reward v u = crossing u v := by
  exact TreeDemand.attain u v

theorem decode (V : Type) (D : Reading V) :
    (∀ x i, terminal (D.lab x) i ≤ D.a x i + 2*charge D x) ∧
    (∀ x y, x ≠ y → pairCost (D.lab x) (D.lab y) ≤ D.b x y + 2*(charge D x + charge D y)) := by
  exact TreeDemand.decode V D

theorem chargeBound (V : Type) [Fintype V] (D : Reading V) :
    ∑ x, charge D x ≤ 2 := by
  exact TreeDemand.chargeBound V D

theorem edge (V : Type) (D : Reading V) (z : Fin 6 → V) (hz : Function.Injective z) :
    68 ≤ edgeCost D z + 2*crossing (D.lab (z 0)) (D.lab (z 1)) + 12*∑ j, charge D (z j) := by
  exact TreeDemand.edge V D z hz

theorem aggregate (V E : Type) [Fintype V] [Fintype E] (D : Reading V)
    (z : E → Fin 6 → V) (hz : ∀ e, Function.Injective (z e)) (Δ : ℕ)
    (hc : ∀ x, occurrences z x ≤ Δ) :
    68 * Fintype.card E ≤ (∑ e, edgeCost D (z e)) +
    2*(∑ e, crossing (D.lab (z e 0)) (D.lab (z e 1))) + 24*Δ := by
  exact TreeDemand.aggregate V E D z hz Δ hc

theorem loss (m K c C O : ℝ) (hm : m ≤ 2*K) (hk : 1 ≤ K)
    (hi : K = c ∨ c+1 ≤ K) (ho : O ≤ C) (hu : O ≤ 68*37*m - 2*37*K + 1)
    (hl : 68*37*m - 2*37*c - 72 ≤ C) : O ≤ 5032*K ∧ K-c ≤ C-O := by
  exact TreeDemand.loss m K c C O hm hk hi ho hu hl

theorem gap (m r K c C O δ : ℝ) (hm : m ≤ 2*K) (hk : 1 ≤ K)
    (hr : 1 ≤ r) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hu : O ≤ 68*r*m - 2*r*K + 1) (hl : 68*r*m - 2*r*c - 24*m ≤ C)
    (ha : C ≤ (1+δ)*O) : r*(K-c) ≤ (67*δ*r+25)*K := by
  exact TreeDemand.gap m r K c C O δ hm hk hr hd hd' hu hl ha

end TreeDemandChallenge
