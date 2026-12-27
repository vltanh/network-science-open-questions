module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

open Finset

namespace SpectralMatching

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def bridge (P : V → V → ℝ) (σ : V → V) : ℕ → Finset V → V → V → ℝ
  | 0, F, u, v => if u ∉ F ∧ u = v then 1 else 0
  | n+1, F, u, v => if u ∈ F then 0 else
      ∑ w, P u (σ w) * bridge P σ n (insert u (insert (σ u) F)) w v

/-- Involutions leaving precisely the vertices in F unmatched. -/
noncomputable def matchings (F : Finset V) : Finset (V → V) := by
  classical
  exact univ.filter (fun σ => Function.Involutive σ ∧ ∀ v, σ v = v ↔ v ∈ F)

/-- Each transposed pair contributes the edge weight once. -/
noncomputable def matchingWeight (P : V → V → ℝ) (σ : V → V) : ℝ :=
  ∏ v, if Fintype.equivFin V v < Fintype.equivFin V (σ v) then P v (σ v) else 1

/-- Perfect matching sum after deleting F. -/
noncomputable def partition (P : V → V → ℝ) (F : Finset V) : ℝ :=
  ∑ σ ∈ matchings F, matchingWeight P σ

/-- Each near-perfect matching has a unique unordered pair of unmatched vertices. -/
noncomputable def nearWeight (P : V → V → ℝ) : ℝ :=
  ∑ F ∈ powersetCard 2 univ, partition P F

/-- Entries of the unrestricted (k+1)-step walk with transition P followed by σ. -/
noncomputable def unrestricted (P : V → V → ℝ) (σ : V → V) : ℕ → V → V → ℝ
  | 0, x, z => P x (σ z)
  | k+1, x, z => ∑ y, P x (σ y) * unrestricted P σ k y z

/-- Includes the zero-step identity transition. -/
noncomputable def walk (P : V → V → ℝ) (σ : V → V) : ℕ → V → V → ℝ
  | 0, x, z => if x = z then 1 else 0
  | k+1, x, z => unrestricted P σ k x z

/-- Total weight of visits to forbidden sites, counted with multiplicity. -/
noncomputable def visits (P : V → V → ℝ) (σ : V → V) (k : ℕ) (F : Finset V) (x z : V) :=
  ∑ i ∈ range (k+1), ∑ v ∈ F, walk P σ i x v * walk P σ (k-i) v z

/-- Total weight of pairs of visits to the same orbit. -/
noncomputable def repeats (P : V → V → ℝ) (σ : V → V) : ℕ → V → V → ℝ
  | 0, _, _ => 0
  | k+1, x, z => ∑ y, P x (σ y) * (repeats P σ k y z + visits P σ k {x,σ x} y z)

/-- A collision at times i and i+g with j steps still to go. Distinct endpoint
orbits rule out the case i = j = 0. -/
noncomputable def charge (r : ℕ → ℝ) (i g j : ℕ) : ℝ :=
  if i + j = 0 then 0 else r g * (min (r i) (r j) + min (r i) (r j))

/-- The total charge over pairs of times, starting with the first i steps unrestricted. -/
noncomputable def budget (r : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, i => budget r k (i+1) + ∑ a ∈ range (k+1), charge r i (a+1) (k-a)

/-- Bounds on entries of products at each length. -/
noncomputable def envelope (t β ρ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => β
  | k+2 => t + β * ρ^k

end SpectralMatching

open SpectralMatching

namespace SpectralMatchingChallenge

variable {V : Type} [Fintype V] [DecidableEq V]
variable {P W : V → V → ℝ} {σ : V → V} {β t ρ ε d L U : ℝ}
variable {x z : V} {n : ℕ} {r : V → ℝ}

theorem switch_identity (sym : ∀ a b, P a b = P b a)
    (n : ℕ) (F : Finset V) (x z : V) :
    ∑ π ∈ matchings (insert x (insert z F)),
        matchingWeight P π * bridge P π (n+1) F x z =
      ∑ σ ∈ matchings F, matchingWeight P σ * bridge P σ n F (σ x) z := by sorry

theorem bridge_reverse (sym : ∀ a b, P a b = P b a) (hi : Function.Involutive σ)
    (n : ℕ) (F : Finset V) (stable : ∀ a ∈ F, σ a ∈ F) (x z : V) :
    bridge P σ n F x z = bridge P σ n F (σ z) (σ x) := by sorry

theorem positive_perfect (even : Even (Fintype.card V)) (sym : ∀ a b, P a b = P b a)
    (hp : ∀ a b, 0 ≤ P a b)
    (walk : ∀ σ : V → V, Function.Involutive σ → ∀ x z, x ≠ z → σ x = x → σ z = z →
      ∃ k, 0 < bridge P σ k ∅ x z) :
    ∃ σ ∈ matchings (∅ : Finset V), 0 < matchingWeight P σ ∧ ∀ v, 0 < P v (σ v) := by sorry

theorem ratio_scale (scale : ∀ i j, P i j = r i * r j * W i j)
    (hr : ∀ i, 0 < r i) (hxz : x ≠ z) :
    partition W {x,z} / partition W ∅ =
      r x * r z * (partition P {x,z} / partition P ∅) := by sorry

theorem near_switch_bounds (even : Even (Fintype.card V)) (sym : ∀ a b, P a b = P b a)
    (hp : ∀ a b, 0 ≤ P a b) (cap : ∀ a b, P a b ≤ β)
    (scale : ∀ a b, W a b = d * P a b) (hd : 0 < d)
    (hn : 2 ≤ n) (hL : 0 < L)
    (fwd : ∀ π : V → V, Function.Involutive π → ∀ a b, a ≠ b → π a ≠ b →
      L ≤ bridge P π n ∅ a b ∧ bridge P π n ∅ a b ≤ U)
    (rev : ∀ σ : V → V, Function.Involutive σ → ∀ a b, a ≠ b → σ a ≠ b →
      L ≤ bridge P σ (n-1) ∅ a b ∧ bridge P σ (n-1) ∅ a b ≤ U) :
    ((Fintype.card V).choose 2 : ℝ) * (L / (U + L * β)) / d ≤ nearWeight W / partition W ∅ ∧
      nearWeight W / partition W ∅ ≤ ((Fintype.card V).choose 2 : ℝ) * (U / L) / d := by sorry

theorem collision_loss (hp : ∀ x y, 0 ≤ P x y) (cap : ∀ x y, P x y ≤ β)
    (row : ∀ x, ∑ y, P x y = 1) (hi : Function.Involutive σ) (k : ℕ)
    (F : Finset V) (x z : V) (hx : x ∉ F) (hz : z ∉ F) (ne : x ≠ z) (hn : σ x ≠ z) :
    unrestricted P σ k x z ≤ bridge P σ (k+1) F x z +
      (k : ℝ) * (F.card + (k : ℝ) + 3) * β^2 := by sorry

theorem spectral_ratio (even : Even (Fintype.card V))
    (sym : ∀ a b, P a b = P b a) (row : ∀ x, ∑ y, P x y = 1)
    (hp : ∀ x y, 0 ≤ P x y) (cap : ∀ x y, P x y ≤ β)
    (scale : ∀ x y, W x y = d * P x y) (hd : 0 < d)
    (gap : ∀ f : V → ℝ, ∑ y, f y = 0 →
      ∑ x, (∑ y, P x y * f y)^2 ≤ ρ^2 * ∑ y, (f y)^2)
    (hρ : ρ^2 ≤ 1) (ht : Fintype.card V * t = 1) (k : ℕ)
    (he : 0 ≤ ε) (mixing : (ρ^2)^k * β ≤ ε^2)
    (L : ℝ) (hL : L = t - ε - ((k : ℝ)+1) * (k+4) * β^2) (hl : 0 < L) :
    0 < partition W ∅ ∧
      ((Fintype.card V).choose 2 : ℝ) * (L / (t + ε + L * β)) / d ≤
        nearWeight W / partition W ∅ ∧
      nearWeight W / partition W ∅ ≤ ((Fintype.card V).choose 2 : ℝ) * ((t + ε) / L) / d := by sorry

theorem budget_loss {r : ℕ → ℝ} (hp : ∀ a b, 0 ≤ P a b) (sym : ∀ a b, P a b = P b a)
    (row : ∀ x, ∑ y, P x y = 1) (hi : Function.Involutive σ)
    (cap : ∀ k x z, walk P σ k x z ≤ r k) (x z : V)
    (hx : x ≠ z) (hn : σ x ≠ z) (k : ℕ) :
    walk P σ k x z ≤ bridge P σ k ∅ x z + budget r k 0 := by sorry

theorem spectral_budget (even : Even (Fintype.card V))
    (sym : ∀ a b, P a b = P b a) (row : ∀ x, ∑ y, P x y = 1)
    (hp : ∀ x y, 0 ≤ P x y) (cap : ∀ x y, P x y ≤ β)
    (scale : ∀ x y, W x y = d * P x y) (hd : 0 < d)
    (gap : ∀ f : V → ℝ, ∑ y, f y = 0 →
      ∑ x, (∑ y, P x y * f y)^2 ≤ ρ^2 * ∑ y, (f y)^2)
    (hρ : 0 ≤ ρ) (ht : Fintype.card V * t = 1) (k : ℕ)
    (L U : ℝ) (hl : 0 < L)
    (forward : L ≤ t - β * ρ^(k+1) - budget (envelope t β ρ) (k+3) 0)
    (reverse : L ≤ t - β * ρ^k - budget (envelope t β ρ) (k+2) 0)
    (uf : t + β * ρ^(k+1) ≤ U) (ur : t + β * ρ^k ≤ U) :
    0 < partition W ∅ ∧
      ((Fintype.card V).choose 2 : ℝ) * (L / (U + L * β)) / d ≤
        nearWeight W / partition W ∅ ∧
      nearWeight W / partition W ∅ ≤ ((Fintype.card V).choose 2 : ℝ) * (U / L) / d := by sorry

end SpectralMatchingChallenge
