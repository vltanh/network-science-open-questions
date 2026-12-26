module

public import FactorObstructions.Stability

public section

open Finset FactorObstructions FactorObstructions.Graph
open scoped Classical

namespace FactorObstructionsChallenge

universe u v

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E}

variable {d B k s r : ℝ} {h m : ℕ} {y : E → ℝ}

theorem packing_max (hg : G.Loopless) (w : E → ℝ) :
    ∃ M, G.Packing M ∧ ∀ x, G.Feasible x → weight w x ≤ ∑ e ∈ M, w e := by
  exact FactorObstructions.Graph.packing_max hg w

theorem interpolation (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (p : Params d B k h) (w : E → ℝ) :
    ∃ M, G.Packing M ∧ ∀ y, G.Relax B h y →
      2 * B * (∑ e, w e) + k * weight w y ≤ (d * B + k) * ∑ e ∈ M, w e := by
  exact FactorObstructions.Graph.interpolation gl hg hd p w

omit [Fintype V] in
theorem capped (gl : G.Loopless) (hd : G.DegreeCap d) (hh : d < (h : ℝ))
    (r : G.Relax B h y) : G.Relax 1 h y := by
  exact FactorObstructions.Graph.capped gl hd hh r

theorem weighted (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (p : Envelope d B s h m) (w : E → ℝ) :
    ∃ M, G.Packing M ∧ ∀ y, G.Relax B h y →
      2 * (∑ e, w e) + s * weight w y ≤ (d + s) * ∑ e ∈ M, w e := by
  exact FactorObstructions.Graph.weighted gl hg hd p w

theorem rigidity (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (h₄ : 4 ≤ d) (w : E → ℝ) :
    G.BaselineOptimal d w ↔ ∀ y, G.Relax 1 3 y → d * weight w y ≤ 2 * ∑ e, w e := by
  exact FactorObstructions.Graph.rigidity gl hg hd h₄ w

theorem optimal_iff_certificate (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (h₄ : 4 ≤ d) (w : E → ℝ) :
    G.BaselineOptimal d w ↔ ∃ p, G.Certificate d w p := by
  exact FactorObstructions.Graph.optimal_iff_certificate gl hg hd h₄ w

omit [Fintype V] in
theorem uniform_radius (G : Graph V E) (k : ℕ) (hk : 4 ≤ k) :
    G.Radius k (2 / (k - (1 : ℝ))) := by
  exact FactorObstructions.Graph.uniform_radius G k hk

theorem stability (gl : G.Loopless) (hg : G.Bridgeless) (hc : G.DegreeCap d)
    (hd : 4 ≤ d) (hr : G.Radius d r) (w : E → ℝ) :
    ∃ M p, G.Packing M ∧ (∀ v, 0 ≤ p v) ∧
      r * G.distance d w p ≤ d * (∑ e ∈ M, w e) - 2 * (∑ e, w e) ∧
      (∀ N, G.Packing N → (∑ e ∈ N, w e) ≤ ∑ e ∈ M, w e) ∧
      ∀ q, (∀ v, 0 ≤ q v) →
        d * (∑ e ∈ M, w e) - 2 * (∑ e, w e) ≤ (d - 2) * G.distance d w q := by
  exact FactorObstructions.Graph.stability gl hg hc hd hr w

theorem bipartite_iff (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (h₄ : 4 ≤ d) (hc : G.Connected) (hn : G.NoPairs)
    (hv : ∃ v, ((G.star v).card : ℝ) < d) :
    G.BaselineOptimal d (fun _ => 1) ↔ G.OneSided d := by
  exact FactorObstructions.Graph.bipartite_iff gl hg hd h₄ hc hn hv

theorem loss (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d) (h₄ : 4 ≤ d) :
    ∃ M, G.Packing M ∧ d * G.miss M ≤ G.deficit d := by
  exact FactorObstructions.Graph.loss gl hg hd h₄

variable {k : ℕ}

theorem loss_large_cuts (gl : G.Loopless) (hc : G.LargeCuts h) (hd : G.DegreeCap d)
    (hl : 3 ≤ h) (hu : (h : ℝ) + 2 ≤ d) (hk : G.DeficiencyCap k) :
    ∃ M, G.Packing M ∧ (d + h - 2) * G.miss M ≤ G.deficit d + ((h : ℝ) - 2) * k := by
  exact FactorObstructions.Graph.loss_large_cuts gl hc hd hl hu hk

theorem factor_threshold (gl : G.Loopless) (hc : G.LargeCuts h) (hd : G.DegreeCap d)
    (hl : 3 ≤ h) (hu : (h : ℝ) + 2 ≤ d) (hk : G.DeficiencyCap 0)
    (hs : G.deficit d < d + h - 2) : ∃ M, G.TwoFactor M := by
  exact FactorObstructions.Graph.factor_threshold gl hc hd hl hu hk hs

theorem criterion {V : Type u} {E : Type v} [Fintype V] [Fintype E] {G : Graph V E}
    (gl : G.Loopless) : (¬∃ M, G.TwoFactor M) ↔
      ∃ (I : Type (max u v)) (_ : Fintype I) (A B : Finset V) (C : I → Finset V),
        G.Obstruction A B C := by
  exact FactorObstructions.Graph.criterion gl

variable {I : Type*} [Fintype I] {A B : Finset V} {C : I → Finset V}

theorem budget (r : G.Regions A B C) (gl : G.Loopless) (d : ℝ) :
    G.deficit d = d * G.surplus A B C + 2 * G.localDeficit d B +
      (∑ i, G.localDeficit d (C i)) + 2 * (G.inside B).card +
      ∑ i, G.penalty d A (C i) := by
  exact FactorObstructions.Graph.Regions.budget r gl d

theorem classification (gl : G.Loopless) (gc : G.Connected) (gh : G.LargeCuts h)
    (gd : G.DegreeCap d) (hh : 3 ≤ h) (hd : 5 ≤ d) (hs : G.deficit d ≤ d + h - 2) :
    (¬∃ M, G.TwoFactor M) ↔
      G.Majority ∨ (G.deficit d = d + h - 2 ∧ G.Reservoir d h) := by
  exact FactorObstructions.Graph.classification gl gc gh gd hh hd hs

theorem base_shape {V : Type u} {E : Type v} [Fintype V] [Fintype E] {G : Graph V E}
    (gl : G.Loopless) (gc : G.Connected) (gh : G.Bridgeless) (gd : G.DegreeCap d)
    (hd : 5 ≤ d) (hs : G.deficit d = d) :
    (¬∃ M, G.TwoFactor M) ↔
      ∃ (I : Type (max u v)) (_ : Fintype I) (A B : Finset V) (C : I → Finset V),
        G.Profile d 2 A B C := by
  exact FactorObstructions.Graph.base_shape gl gc gh gd hd hs

variable {d m : ℕ}

theorem primitive_criterion {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    {G : Graph V E} (gl : G.Loopless) (gd : G.RegularOn univ d)
    (ho : Odd d) (hd : 3 ≤ d) :
    G.Primitive d ↔
      ∃ (I : Type (max u v)) (_ : Fintype I) (A B : Finset V) (C : I → Finset V),
        G.Obstruction A B C := by
  exact FactorObstructions.Graph.primitive_criterion gl gd ho hd

theorem decompose (gl : G.Loopless) :
    G.omissions = ∑ S ∈ G.blocks, (G.piece S).omissions := by
  exact FactorObstructions.Graph.decompose gl

theorem primitive_local (gl : G.Loopless) (gd : G.RegularOn univ d) (ho : Odd d)
    (hd : 5 ≤ d) :
    G.Primitive d ↔ ∃ S ∈ G.blocks, d ≤ (G.cut S).card ∧ ¬∃ M, (G.piece S).TwoFactor M := by
  exact FactorObstructions.Graph.primitive_local gl gd ho hd

theorem leaf_bound (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) :
    2 + (d-2) * G.omissions ≤ G.leaves.card ∧
      (2 + (d-2) * G.omissions = G.leaves.card ↔ G.ExtremalLeaves d) := by
  exact FactorObstructions.Graph.leaf_bound gl gc gd hd hb

theorem allowances (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) (hm : G.MinLeaves m) :
    m * G.leaves.card + G.omissions + 2 * G.innerCount ≤ Fintype.card V ∧
      (1 + (d-2) * m) * G.leaves.card + 2 * G.innerCount ≤ 2 + (d-2) * Fintype.card V := by
  exact FactorObstructions.Graph.allowances gl gc gd hd hb hm

theorem order_multi (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) :
    6 + (3*d-5) * G.omissions ≤ Fintype.card V ∧
    (6 + (3*d-5) * G.omissions = Fintype.card V ↔ G.MinimalOrder 3) := by
  exact FactorObstructions.Graph.order_multi gl gc gd hd hb

theorem order_simple (gl : G.Loopless) (gp : G.NoParallel) (gc : G.Connected)
    (gd : G.RegularOn univ d) (hd : 5 ≤ d) (hb : G.bridges.Nonempty) :
    2 * (d+2) + (d^2-3) * G.omissions ≤ Fintype.card V ∧
    (2 * (d+2) + (d^2-3) * G.omissions = Fintype.card V ↔ G.MinimalOrder (d+2)) := by
  exact FactorObstructions.Graph.order_simple gl gp gc gd hd hb

theorem joint (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) (hm : G.MinLeaves m)
    (hr : 2 + (d-2) * G.omissions < G.leaves.card) :
    m * G.leaves.card + G.omissions + 2 ≤ Fintype.card V ∧
      (1 + (d-2) * m) * G.leaves.card ≤ (d-2) * Fintype.card V := by
  exact FactorObstructions.Graph.joint gl gc gd hd hb hm hr

end FactorObstructionsChallenge
