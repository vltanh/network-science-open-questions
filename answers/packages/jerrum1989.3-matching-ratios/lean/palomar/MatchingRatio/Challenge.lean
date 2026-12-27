module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V]

abbrev Edges (V : Type*) := Finset (Finset V)

def Pairs (G : Edges V) : Prop := ∀ e ∈ G, #e = 2

def Matching (M : Edges V) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ u ∈ e, u ∈ f → e = f

def free (M : Edges V) (u : V) : Prop := ∀ e ∈ M, u ∉ e

def inside (M : Edges V) (S : Finset V) : Edges V :=
  M.filter fun e => e ⊆ S

def Closed (G : Edges V) (S : Finset V) : Prop :=
  ∀ e ∈ G, ∀ u ∈ e, u ∈ S → e ⊆ S

def covered (M : Edges V) := M.biUnion id

noncomputable def ensemble (G : Edges V) : Finset (Edges V) := by
  classical
  exact G.powerset.filter Matching

noncomputable def mass (b : Finset V → ℝ) (M : Edges V) := ∏ e ∈ M, b e

/-- Matchings whose set of uncovered vertices is exactly A. -/
noncomputable def states (G : Edges V) (A : Finset V) : Finset (Edges V) := by
  classical
  exact (ensemble G).filter (fun M => ∀ u, free M u ↔ u ∈ A)

noncomputable def Z (G : Edges V) (b : Finset V → ℝ) (A : Finset V) :=
  ∑ M ∈ states G A, mass b M

noncomputable def wt (G : Edges V) (b : Finset V → ℝ) (M : Edges V) :=
  mass b M / Z G b ∅

noncomputable def ratio (G : Edges V) (b : Finset V → ℝ) (A : Finset V) :=
  ∑ M ∈ states G A, wt G b M

noncomputable def C (G : Edges V) (b : Finset V → ℝ) (u v : V) := ratio G b {u,v}

noncomputable def height [Fintype V] (G : Edges V) (b : Finset V → ℝ) (u : V) :=
  univ.sup' ⟨u,mem_univ u⟩ (C G b u)

structure Model (G : Edges V) (b : Finset V → ℝ) (K : ℝ) : Prop where
  graph : Pairs G
  one : 1 ≤ K
  lower : ∀ e ∈ G, 1 ≤ b e
  upper : ∀ e ∈ G, b e ≤ K
  perfect : 0 < Z G b ∅

namespace Linear

def degree (q : ℕ) := q * 2 ^ (q - 1)

end Linear

def Preserves (G : Edges V) (x : Finset V → ℝ) (π : V ↪ V) :=
  (∀ e ∈ G, e.map π ∈ G) ∧ ∀ e ∈ G, x (e.map π) = x e

def Split (G : Edges V) (H : Finset V) :=
  ∀ x y : V, ({x,y} : Finset V) ∈ G → (x ∈ H ↔ y ∉ H)

def Represents (G : Edges V) (b : Finset V → ℝ) (R H : Finset V) : Prop :=
  ∀ x ∈ H, ∃ y ∈ R, ∃ π : V ↪ V, Preserves G b π ∧ π y = x

noncomputable def tiles (G : Edges V) (S : Finset V) :=
  (ensemble G).filter fun M => covered M = S

noncomputable def count (G : Edges V) (S : Finset V) := #(tiles G S)

def Apart (G : Edges V) (S T : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, ({x,y} : Finset V) ∉ G

structure Half (G : Edges V) (S : Finset V) (x a c u v : V) : Prop where
  odd : #S % 2 = 1
  distinct : [x,a,c,u,v].Nodup
  left : x ∈ S
  right : c ∈ S
  root : a ∈ S
  port₁ : u ∈ S
  port₂ : v ∈ S
  xa : ({x,a} : Finset V) ∈ G
  au : ({a,u} : Finset V) ∈ G
  av : ({a,v} : Finset V) ∈ G
  cu : ({c,u} : Finset V) ∈ G
  cv : ({c,v} : Finset V) ∈ G
  tip : ∀ z ∈ S, ({x,z} : Finset V) ∈ G → z = a
  forks : ∀ z ∈ S, ({a,z} : Finset V) ∈ G → z = x ∨ z = u ∨ z = v
  fork : ∀ z ∈ S, ({c,z} : Finset V) ∈ G → z = u ∨ z = v

def core (S : Finset V) (x a c : V) := S \ {x,a,c}

noncomputable def tips (G : Edges V) (S H : Finset V) := ∑ x ∈ H, count G (S.erase x)

variable [Fintype V]

def missed (M : Edges V) : Finset V := univ \ covered M

noncomputable def near (G : Edges V) (b : Finset V → ℝ) :=
  (∑ M ∈ ensemble G with #(missed M) = 2, mass b M) / Z G b ∅

noncomputable def scale (G : Edges V) (K : ℝ) :=
  1 + #G * (3*K^2*(Fintype.card V : ℝ)^10 + 2*K)

noncomputable def levels (G : Edges V) (b : Finset V → ℝ) : Finset ℝ := by
  classical
  exact univ.image (height G b)

noncomputable def sideLevels (G : Edges V) (b : Finset V → ℝ) (H : Finset V) :=
  H.image (height G b)

noncomputable def sideScale (G : Edges V) (K : ℝ) := 1 + 4 * #G * K

noncomputable def edgeLevel (G : Edges V) (b : Finset V → ℝ) (H e : Finset V) :=
  ∑ x ∈ e ∩ H, height G b x

noncomputable def volume (G : Edges V) (b : Finset V → ℝ) (H : Finset V) (t : ℝ) :=
  ∑ e ∈ G with edgeLevel G b H e = t, b e

variable {I : Type*}

structure Bands (G : Edges V) (b : Finset V → ℝ) (idx : V → I) (w : I → ℝ)
    (L : ℝ) : Prop where
  one : 1 ≤ L
  attain : ∀ i, ∃ x, w i = height G b x
  range : ∀ x, height G b x ≤ w (idx x) ∧ w (idx x) ≤ height G b x * L

end MatchingRatio

open MatchingRatio

namespace MatchingRatioChallenge

variable {V : Type*} [DecidableEq V] {G : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B H R S T : Finset V} {u v w x y z a c d e i j : V}

theorem amplify (g : Pairs G) (dis : Disjoint S T)
    (h : Half G S x a c u v) (k : Half G T y e d i j)
    (ed : ({c,d} : Finset V) ∈ G) (sep : Apart (G.erase {c,d}) S T) :
    count G (S ∪ T) = count G (core S x a c) * count G (core T y e d) ∧
    count G ((S ∪ T) \ {x,y}) =
      4 * count G (core S x a c \ {u,v}) * count G (core T y e d \ {i,j}) := by sorry

theorem root_join (g : Pairs G) (dis : Disjoint S T) (odd : #S % 2 = 1)
    (us : u ∈ S) (vt : v ∈ T)
    (e : ({u,v} : Finset V) ∈ G) (sep : Apart (G.erase {u,v}) S T) :
    count G (S ∪ T) = count G (S.erase u) * count G (T.erase v) := by sorry

theorem extend_roots (g : Pairs G) (dis : Disjoint S T) (xs : x ∉ S) (xt : x ∉ T)
    (sa : A ⊆ S) (tb : B ⊆ T) (adj : ∀ v ∈ A ∪ B, ({x,v} : Finset V) ∈ G) :
    2 * tips G S A * tips G T B ≤ tips G (insert x (S ∪ T)) (A ∪ B) := by sorry

variable [Fintype V]

theorem join_lower (g : Pairs G) (dis : Disjoint S T) (all : S ∪ T = univ)
    (sa : A ⊆ S) (tb : B ⊆ T) :
    (tips G S A : ℝ) * tips G T B / count G univ ≤ near G (fun _ => 1) := by sorry

theorem pair_ratio (G : Edges V) (x y : V) :
    C G (fun _ => 1) x y =
      (count G (univ \ {x,y}) : ℝ) / count G univ := by sorry

theorem pair_lower (G : Edges V) (ne : x ≠ y) :
    (count G (univ \ {x,y}) : ℝ) / count G univ ≤ near G (fun _ => 1) := by sorry

theorem pair_bound (h : Model G b K) (v t : V) :
    C G b v t ≤ scale G K ^ Linear.degree #(levels G b) := by sorry

theorem ratio_bound (h : Model G b K) :
    near G b ≤ (Fintype.card V : ℝ)^2 * scale G K ^ Linear.degree #(levels G b) := by sorry

theorem band_bound {I : Type*} [Fintype I] {idx : V → I} {w : I → ℝ} {L : ℝ}
    (h : Model G b K) (o : Bands G b idx w L) :
    near G b ≤ (Fintype.card V : ℝ)^2 * (scale G K * L^2) ^ Linear.degree (Fintype.card I) := by sorry

theorem orbit_bound (h : Model G b K) (o : Represents G b R univ) :
    near G b ≤ (Fintype.card V : ℝ)^2 * scale G K ^ Linear.degree #R := by sorry

theorem product_bound (h : Model G b K) (s : Split G H) (uh : u ∈ H) :
    height G b u ≤
      2 * ∏ t ∈ sideLevels G b H with t < height G b u, (1 + 4 * volume G b H t) := by sorry

theorem volume_sum (h : Model G b K) (s : Split G H) :
    ∑ t ∈ sideLevels G b H, volume G b H t = ∑ e ∈ G, b e := by sorry

theorem bipartite (h : Model G b K) (s : Split G H) :
    near G b ≤ (#H : ℝ) * #Hᶜ * (2 * sideScale G K ^ (#(sideLevels G b H) - 1)) := by sorry

theorem side_orbits (h : Model G b K) (s : Split G H) (o : Represents G b R H) :
    near G b ≤ (#H : ℝ) * #Hᶜ * (2 * sideScale G K ^ (#R - 1)) := by sorry

end MatchingRatioChallenge
