module

public import DisjointDensity.Scaling

public section
open Finset
open DisjointDensity
open scoped Classical

namespace DisjointDensityChallenge

theorem regular (V : Type) [Fintype V] (H : Arc V) (h : Simple H) :
    Simple (build H) ∧ ∀ x, #(univ.filter (build H x)) = (Fintype.card V - 1) * width V := by
  exact DisjointDensity.regular V H h

theorem deficit (s t q e M B : ℕ) (hs : 0 < s) (ht : 0 < t)
    (hn : s + t ≤ 2*M) (he : e + q = s*t) (hb : 4*B < M)
    (hm : Meets M B ((e : ℝ) / Real.sqrt ((s : ℝ)*t))) :
    s + t = 2*M ∧ q ≤ 2*B ∧ M^2 ≤ s*t + 4*B := by
  exact DisjointDensity.deficit s t q e M B hs ht hn he hb hm

theorem blocks (V : Type) [Fintype V] (H : Arc V) (S T : Finset (Point V))
    (h : Disjoint S T) (hc : S ∪ T = univ)
    (hq : 2 * missing (build H) S T + 2 < width V) :
    ∃ X : Finset V, S = block X ∧ T = block Xᶜ := by
  exact DisjointDensity.blocks V H S T h hc hq

theorem cost (V : Type) [Fintype V] (H : Arc V) (X : Finset V) :
    missing (build H) (block X) (block Xᶜ) = 2 * edges H X Xᶜ := by
  exact DisjointDensity.cost V H X

theorem reduction (V : Type) [Fintype V] (H : Arc V) (a B : ℕ)
    (ha : 1 ≤ a) (hn : Fintype.card V = 2*a) (hb : B ≤ a^2) :
    Accepts (build H) (half V) B ↔ Bisects H B := by
  exact DisjointDensity.reduction V H a B ha hn hb

theorem sampleCounts (V C : Type) [Fintype V] [Fintype C] (H : Arc V)
    (h : ∀ u, ¬ H u u) (S T : Finset (V × C)) :
    (∑ f : V → C, #(sample S f)) * Fintype.card C = Fintype.card (V → C) * #S ∧
    (∑ f : V → C, edges H (sample S f) (sample T f)) * Fintype.card C ^ 2 =
      Fintype.card (V → C) * edges (blow C H) S T := by
  exact DisjointDensity.sampleCounts V C H h S T

theorem scaling (V C : Type) [Fintype V] [Fintype C] [Nonempty C]
    (H : Arc V) (h : ∀ u, ¬ H u u) (d : ℝ) (hd : 0 ≤ d) :
    Upper (blow C H) (Fintype.card C * d) ↔ Upper H d := by
  exact DisjointDensity.scaling V C H h d hd

end DisjointDensityChallenge
