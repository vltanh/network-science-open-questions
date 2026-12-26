module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions

/-- Edges have labels so several edges may join one pair of vertices. -/
structure Graph (V E : Type*) where
  left : E → V
  right : E → V

variable {V E : Type*}

namespace Graph

def Loopless (G : Graph V E) := ∀ e, G.left e ≠ G.right e

def hits (G : Graph V E) (v : V) (e : E) := G.left e = v ∨ G.right e = v

def crosses (G : Graph V E) (S : Finset V) (e : E) :=
  ¬ (G.left e ∈ S ↔ G.right e ∈ S)

variable [Fintype V] [Fintype E]

noncomputable def star (G : Graph V E) (v : V) := univ.filter (G.hits v)

noncomputable def cut (G : Graph V E) (S : Finset V) := univ.filter (G.crosses S)

noncomputable def weight (w : E → ℝ) (x : E → ℝ) := ∑ e, w e * x e

variable {I : Type*} [Fintype I]

def Packing (G : Graph V E) (N : Finset E) : Prop :=
  ∀ v, (N ∩ G.star v).card = 0 ∨ (N ∩ G.star v).card = 2

noncomputable def blossom (G : Graph V E) (x : E → ℝ) (S : Finset V) (A : Finset E) : ℝ :=
  ∑ e ∈ G.cut S, if e ∈ A then 1 - x e else x e

structure Feasible (G : Graph V E) (x : E → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ x e
  bound : ∀ e, x e ≤ 1
  degree : ∀ v, ∑ e ∈ G.star v, x e ≤ 2
  valid : ∀ S A, A ⊆ G.cut S → Odd A.card → 1 ≤ G.blossom x S A

def Bridgeless (G : Graph V E) : Prop := ∀ S, (G.cut S).card ≠ 1

def DegreeCap (G : Graph V E) (d : ℝ) : Prop := ∀ v, ((G.star v).card : ℝ) ≤ d

structure Relax (G : Graph V E) (B : ℝ) (h : ℕ) (y : E → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ y e
  bound : ∀ e, y e ≤ B
  degree : ∀ v, ∑ e ∈ G.star v, y e ≤ 2
  valid : ∀ S, (G.cut S).card < h → ∀ A, A ⊆ G.cut S → Odd A.card → 1 ≤ G.blossom y S A

structure Params (d B k : ℝ) (h : ℕ) : Prop where
  cap : 4 ≤ d
  positive : 1 ≤ B
  lower : 0 ≤ k
  size : k ≤ 2 * ((h : ℝ) - 2)
  box : k * (B - 1) ≤ (d - 4) * B

structure Envelope (d B s : ℝ) (h m : ℕ) : Prop where
  cap : 3 ≤ d
  floor : 1 ≤ B
  box : B ≤ 2
  compatible : B = 1 ∨ (h : ℝ) ≤ d
  size : 3 ≤ h
  last : m ≤ h ∧ h ≤ m+1 ∧ Odd m
  nonneg : 0 ≤ s
  first : s * B ≤ 2 * ((h : ℝ) - 2)
  final : s * (1 + m * (B - 1)) ≤ 2 * ((h : ℝ) - 2) + (d - 4) * ((m : ℝ) - 1)

def BaselineOptimal (G : Graph V E) (d : ℝ) (w : E → ℝ) : Prop :=
  ∀ M, G.Packing M → d * (∑ e ∈ M, w e) ≤ 2 * ∑ e, w e

noncomputable def full (G : Graph V E) (d : ℝ) : Finset V :=
  univ.filter fun v => ((G.star v).card : ℝ) = d

def mates (G : Graph V E) (a b : E) := a ≠ b ∧ ∃ S, G.cut S = {a,b}

noncomputable def series (G : Graph V E) (a : E) : Finset E :=
  univ.filter (Relation.EqvGen G.mates a)

def Certificate (G : Graph V E) (d : ℝ) (w : E → ℝ) (p : V → ℝ) : Prop :=
  (∀ v, 0 ≤ p v) ∧ ∀ e, (∑ a ∈ G.series e, w a) =
    ∑ v ∈ G.full d, p v * (G.star v ∩ G.series e).card

def NoPairs (G : Graph V E) : Prop := ∀ S, (G.cut S).card ≠ 2

structure Radius (G : Graph V E) (d r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 2
  row : ∀ v, ((G.star v).card : ℝ) < d →
    r * (G.star v).card ≤ 2 * (d - (G.star v).card)
  cut : ∀ S, 3 ≤ (G.cut S).card →
    r * (G.cut S).card ≤ 2 * ((G.cut S).card - (2 : ℝ))

noncomputable def residual (G : Graph V E) (d : ℝ) (w : E → ℝ) (p : V → ℝ)
    (K : Finset E) : ℝ :=
  (∑ e ∈ K, w e) - ∑ v ∈ G.full d, p v * (G.star v ∩ K).card

noncomputable def distance (G : Graph V E) (d : ℝ) (w : E → ℝ) (p : V → ℝ) : ℝ :=
  ∑ K ∈ univ.image G.series, |G.residual d w p K|

def Connected (G : Graph V E) := ∀ S : Finset V, S.Nonempty → G.cut S = ∅ → S = univ

def OneSided (G : Graph V E) (d : ℝ) :=
  ∃ S, (∀ e, G.crosses S e) ∧ ∀ v, v ∉ S → ((G.star v).card : ℝ) = d

def Adjacent (G : Graph V E) (v u : V) :=
  ∃ e, G.left e = v ∧ G.right e = u ∨ G.right e = v ∧ G.left e = u

def Independent (G : Graph V E) (S : Finset V) :=
  ∀ v ∈ S, ∀ u ∈ S, ¬ G.Adjacent v u

noncomputable def nbrs (G : Graph V E) (S : Finset V) : Finset V :=
  univ.filter fun u => ∃ v ∈ S, G.Adjacent v u

def DeficiencyCap (G : Graph V E) (k : ℕ) :=
  ∀ S, G.Independent S → S.card ≤ (G.nbrs S).card + k

def LargeCuts (G : Graph V E) (h : ℕ) := ∀ S, (G.cut S).card < h → G.cut S = ∅

noncomputable def miss (G : Graph V E) (M : Finset E) :=
  (univ.filter fun v => (M ∩ G.star v).card = 0).card

noncomputable def deficit (G : Graph V E) (d : ℝ) :=
  ∑ v : V, (d - ((G.star v).card : ℝ))

def RegularOn (G : Graph V E) (M : Finset E) (k : ℕ) : Prop :=
  ∀ v, (M ∩ G.star v).card = k

def TwoFactor (G : Graph V E) (M : Finset E) := G.RegularOn M 2

def Primitive (G : Graph V E) (d : ℕ) : Prop :=
  ¬ ∃ M k l, 0 < k ∧ 0 < l ∧ k + l = d ∧ G.RegularOn M k ∧ G.RegularOn Mᶜ l

structure Regions (G : Graph V E) (A B : Finset V) (C : I → Finset V) : Prop where
  independent : G.Independent A
  separate : ∀ v ∈ A, v ∉ B
  away : ∀ i v, v ∈ C i → v ∉ A ∧ v ∉ B
  parts : ∀ i j v, v ∈ C i → v ∈ C j → i = j
  total : ∀ v, v ∈ A ∨ v ∈ B ∨ ∃ i, v ∈ C i
  closed : ∀ i j e, G.left e ∈ C i → G.right e ∈ C j → i = j

def between (G : Graph V E) (A B : Finset V) (e : E) :=
  G.left e ∈ A ∧ G.right e ∈ B ∨ G.right e ∈ A ∧ G.left e ∈ B

noncomputable def boundary (G : Graph V E) (A B : Finset V) :=
  univ.filter (G.between A B)

noncomputable def inside (G : Graph V E) (B : Finset V) :=
  univ.filter fun e => G.left e ∈ B ∧ G.right e ∈ B

structure Obstruction (G : Graph V E) (A B : Finset V) (C : I → Finset V) : Prop
    extends G.Regions A B C where
  excess : B.card + (∑ i, (G.boundary A (C i)).card / 2) < A.card

noncomputable def localDeficit (G : Graph V E) (d : ℝ) (A : Finset V) :=
  ∑ v ∈ A, (d - ((G.star v).card : ℝ))

noncomputable def surplus (G : Graph V E) (A B : Finset V) (C : I → Finset V) : ℝ :=
  (A.card : ℝ) - B.card - ∑ i, (((G.boundary A (C i)).card / 2 : ℕ) : ℝ)

noncomputable def penalty (G : Graph V E) (d : ℝ) (A S : Finset V) : ℝ :=
  (d - 4) * (((G.boundary A S).card / 2 : ℕ) : ℝ) +
    (G.cut S).card - ((2 : ℕ) : ℝ) * (((G.boundary A S).card % 2 : ℕ) : ℝ)

structure Profile (G : Graph V E) (d : ℝ) (h : ℕ) (A B : Finset V)
    (C : I → Finset V) : Prop extends G.Regions A B C where
  gap : A.card = B.card + 1
  empty : G.inside B = ∅
  full : ∀ v, v ∉ A → ((G.star v).card : ℝ) = d
  payments : ∀ i, (C i).Nonempty →
    (G.boundary A (C i)).card = 1 ∧ (G.boundary B (C i)).card + 1 = h

def Majority (G : Graph V E) :=
  ∃ A, G.Independent A ∧ Fintype.card V < 2 * A.card

def Reservoir (G : Graph V E) (d : ℝ) (h : ℕ) :=
  ∃ A B T, G.Profile d h A B (fun _ : Unit => T) ∧ T.Nonempty

def IsBridge (G : Graph V E) (e : E) : Prop := ∃ S, G.cut S = {e}

noncomputable def bridges (G : Graph V E) := univ.filter G.IsBridge

def Together (G : Graph V E) (u v : V) :=
  ∀ S, (G.cut S).card ≤ 1 → (u ∈ S ↔ v ∈ S)

noncomputable def block (G : Graph V E) (v : V) := univ.filter (G.Together v)

noncomputable def blocks (G : Graph V E) := univ.image G.block

noncomputable def leaves (G : Graph V E) :=
  G.blocks.filter fun S => (G.cut S).card = 1

noncomputable def piece (G : Graph V E) (S : Finset V) : Graph ↥S ↥(G.inside S) where
  left e := ⟨G.left e, ((Finset.mem_filter.mp e.property).2).1⟩
  right e := ⟨G.right e, ((Finset.mem_filter.mp e.property).2).2⟩

noncomputable def omissions (G : Graph V E) :=
  sInf {k : ℕ | ∃ M, G.Packing M ∧ G.miss M = k}

def NoParallel (G : Graph V E) :=
  ∀ u v, u ≠ v → ∀ a b, G.hits u a → G.hits v a → G.hits u b → G.hits v b → a = b

def ExtremalLeaves (G : Graph V E) (d : ℕ) := ∀ S ∈ G.blocks,
  (G.cut S).card ≤ 2 ∨ ((G.cut S).card = d ∧ (G.piece S).omissions = 1)

def inner (G : Graph V E) (S : Finset V) := (G.cut S).card ≠ 1 ∧ 1 < S.card

noncomputable def innerCount (G : Graph V E) := (G.blocks.filter G.inner).card

def MinLeaves (G : Graph V E) (m : ℕ) := ∀ S ∈ G.blocks, (G.cut S).card = 1 → m ≤ S.card

def MinimalOrder (G : Graph V E) (m : ℕ) :=
  ∀ S ∈ G.blocks, if (G.cut S).card = 1 then S.card = m else S.card = 1

end Graph

end FactorObstructions

open FactorObstructions FactorObstructions.Graph

namespace FactorObstructionsChallenge

universe u v

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E}

variable {d B k s r : ℝ} {h m : ℕ} {y : E → ℝ}

theorem packing_max (hg : G.Loopless) (w : E → ℝ) :
    ∃ M, G.Packing M ∧ ∀ x, G.Feasible x → weight w x ≤ ∑ e ∈ M, w e := by sorry

theorem interpolation (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (p : Params d B k h) (w : E → ℝ) :
    ∃ M, G.Packing M ∧ ∀ y, G.Relax B h y →
      2 * B * (∑ e, w e) + k * weight w y ≤ (d * B + k) * ∑ e ∈ M, w e := by sorry

omit [Fintype V] in
theorem capped (gl : G.Loopless) (hd : G.DegreeCap d) (hh : d < (h : ℝ))
    (r : G.Relax B h y) : G.Relax 1 h y := by sorry

theorem weighted (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (p : Envelope d B s h m) (w : E → ℝ) :
    ∃ M, G.Packing M ∧ ∀ y, G.Relax B h y →
      2 * (∑ e, w e) + s * weight w y ≤ (d + s) * ∑ e ∈ M, w e := by sorry

theorem rigidity (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (h₄ : 4 ≤ d) (w : E → ℝ) :
    G.BaselineOptimal d w ↔ ∀ y, G.Relax 1 3 y → d * weight w y ≤ 2 * ∑ e, w e := by sorry

theorem optimal_iff_certificate (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (h₄ : 4 ≤ d) (w : E → ℝ) :
    G.BaselineOptimal d w ↔ ∃ p, G.Certificate d w p := by sorry

omit [Fintype V] in
theorem uniform_radius (G : Graph V E) (k : ℕ) (hk : 4 ≤ k) :
    G.Radius k (2 / (k - (1 : ℝ))) := by sorry

theorem stability (gl : G.Loopless) (hg : G.Bridgeless) (hc : G.DegreeCap d)
    (hd : 4 ≤ d) (hr : G.Radius d r) (w : E → ℝ) :
    ∃ M p, G.Packing M ∧ (∀ v, 0 ≤ p v) ∧
      r * G.distance d w p ≤ d * (∑ e ∈ M, w e) - 2 * (∑ e, w e) ∧
      (∀ N, G.Packing N → (∑ e ∈ N, w e) ≤ ∑ e ∈ M, w e) ∧
      ∀ q, (∀ v, 0 ≤ q v) →
        d * (∑ e ∈ M, w e) - 2 * (∑ e, w e) ≤ (d - 2) * G.distance d w q := by sorry

theorem bipartite_iff (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d)
    (h₄ : 4 ≤ d) (hc : G.Connected) (hn : G.NoPairs)
    (hv : ∃ v, ((G.star v).card : ℝ) < d) :
    G.BaselineOptimal d (fun _ => 1) ↔ G.OneSided d := by sorry

theorem loss (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d) (h₄ : 4 ≤ d) :
    ∃ M, G.Packing M ∧ d * G.miss M ≤ G.deficit d := by sorry

variable {k : ℕ}

theorem loss_large_cuts (gl : G.Loopless) (hc : G.LargeCuts h) (hd : G.DegreeCap d)
    (hl : 3 ≤ h) (hu : (h : ℝ) + 2 ≤ d) (hk : G.DeficiencyCap k) :
    ∃ M, G.Packing M ∧ (d + h - 2) * G.miss M ≤ G.deficit d + ((h : ℝ) - 2) * k := by sorry

theorem factor_threshold (gl : G.Loopless) (hc : G.LargeCuts h) (hd : G.DegreeCap d)
    (hl : 3 ≤ h) (hu : (h : ℝ) + 2 ≤ d) (hk : G.DeficiencyCap 0)
    (hs : G.deficit d < d + h - 2) : ∃ M, G.TwoFactor M := by sorry

theorem criterion {V : Type u} {E : Type v} [Fintype V] [Fintype E] {G : Graph V E}
    (gl : G.Loopless) : (¬∃ M, G.TwoFactor M) ↔
      ∃ (I : Type (max u v)) (_ : Fintype I) (A B : Finset V) (C : I → Finset V),
        G.Obstruction A B C := by sorry

variable {I : Type*} [Fintype I] {A B : Finset V} {C : I → Finset V}

theorem budget (r : G.Regions A B C) (gl : G.Loopless) (d : ℝ) :
    G.deficit d = d * G.surplus A B C + 2 * G.localDeficit d B +
      (∑ i, G.localDeficit d (C i)) + 2 * (G.inside B).card +
      ∑ i, G.penalty d A (C i) := by sorry

theorem classification (gl : G.Loopless) (gc : G.Connected) (gh : G.LargeCuts h)
    (gd : G.DegreeCap d) (hh : 3 ≤ h) (hd : 5 ≤ d) (hs : G.deficit d ≤ d + h - 2) :
    (¬∃ M, G.TwoFactor M) ↔
      G.Majority ∨ (G.deficit d = d + h - 2 ∧ G.Reservoir d h) := by sorry

theorem base_shape {V : Type u} {E : Type v} [Fintype V] [Fintype E] {G : Graph V E}
    (gl : G.Loopless) (gc : G.Connected) (gh : G.Bridgeless) (gd : G.DegreeCap d)
    (hd : 5 ≤ d) (hs : G.deficit d = d) :
    (¬∃ M, G.TwoFactor M) ↔
      ∃ (I : Type (max u v)) (_ : Fintype I) (A B : Finset V) (C : I → Finset V),
        G.Profile d 2 A B C := by sorry

variable {d m : ℕ}

theorem primitive_criterion {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    {G : Graph V E} (gl : G.Loopless) (gd : G.RegularOn univ d)
    (ho : Odd d) (hd : 3 ≤ d) :
    G.Primitive d ↔
      ∃ (I : Type (max u v)) (_ : Fintype I) (A B : Finset V) (C : I → Finset V),
        G.Obstruction A B C := by sorry

theorem decompose (gl : G.Loopless) :
    G.omissions = ∑ S ∈ G.blocks, (G.piece S).omissions := by sorry

theorem primitive_local (gl : G.Loopless) (gd : G.RegularOn univ d) (ho : Odd d)
    (hd : 5 ≤ d) :
    G.Primitive d ↔ ∃ S ∈ G.blocks, d ≤ (G.cut S).card ∧ ¬∃ M, (G.piece S).TwoFactor M := by sorry

theorem leaf_bound (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) :
    2 + (d-2) * G.omissions ≤ G.leaves.card ∧
      (2 + (d-2) * G.omissions = G.leaves.card ↔ G.ExtremalLeaves d) := by sorry

theorem allowances (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) (hm : G.MinLeaves m) :
    m * G.leaves.card + G.omissions + 2 * G.innerCount ≤ Fintype.card V ∧
      (1 + (d-2) * m) * G.leaves.card + 2 * G.innerCount ≤ 2 + (d-2) * Fintype.card V := by sorry

theorem order_multi (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) :
    6 + (3*d-5) * G.omissions ≤ Fintype.card V ∧
    (6 + (3*d-5) * G.omissions = Fintype.card V ↔ G.MinimalOrder 3) := by sorry

theorem order_simple (gl : G.Loopless) (gp : G.NoParallel) (gc : G.Connected)
    (gd : G.RegularOn univ d) (hd : 5 ≤ d) (hb : G.bridges.Nonempty) :
    2 * (d+2) + (d^2-3) * G.omissions ≤ Fintype.card V ∧
    (2 * (d+2) + (d^2-3) * G.omissions = Fintype.card V ↔ G.MinimalOrder (d+2)) := by sorry

theorem joint (gl : G.Loopless) (gc : G.Connected) (gd : G.RegularOn univ d)
    (hd : 5 ≤ d) (hb : G.bridges.Nonempty) (hm : G.MinLeaves m)
    (hr : 2 + (d-2) * G.omissions < G.leaves.card) :
    m * G.leaves.card + G.omissions + 2 ≤ Fintype.card V ∧
      (1 + (d-2) * m) * G.leaves.card ≤ (d-2) * Fintype.card V := by sorry

end FactorObstructionsChallenge
