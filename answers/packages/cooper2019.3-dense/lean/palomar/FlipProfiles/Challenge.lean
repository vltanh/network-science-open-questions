module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

/-!
# Lower bounds and a cutoff profile for regular flips

The formal statements cover finite estimates for cut growth, survival,
the spectral drift test, matching witnesses, layers and evaluation, and
a total variation limit given likelihood approximation. The combinatorial
models, the verification of these hypotheses and the mixing bounds are
manuscript arguments.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace FlipProfiles

/-- Crossing indicator for a cut. -/
def cross (a b : Bool) : ℕ := if a = b then 0 else 1

/-- Real quadratic increment of a complementary flip. -/
def change (a b c w : ℝ) := 2*(a-w)*(b-c)

/-- Increasing transform for the complementary eigenvalue. -/
def scale (a x : ℝ) := a*x/(a+x)

/-- Discounted increments. -/
def noise (q : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => q * noise q z i + z i

/-- Complement of the matching with partner function M. -/
def adj {V : Type} (M : V → V) (a b : V) := a ≠ b ∧ M a ≠ b

/-- Legal flip along an ordered walk in the complement. -/
def legal {V : Type} (M : V → V) (a b c w : V) :=
  adj M a b ∧ adj M b c ∧ adj M c w ∧ a ≠ c ∧ b ≠ w ∧ a ≠ w ∧
    ¬ adj M a c ∧ ¬ adj M b w

/-- Probability shortfall for a likelihood ratio. -/
def loss (z : ℝ) := max (1-z) 0

/-- Mass that a statistic assigns to k. -/
def atom {I : Type} [Fintype I] (p : I → ℝ) (X : I → ℕ) (k : ℕ) :=
  ∑ i, if X i = k then p i else 0

/-- Total variation for a density relative to a probability vector. -/
def deficit {I : Type} [Fintype I] (p D : I → ℝ) :=
  ∑ i, p i * loss (D i)

end FlipProfiles

open FlipProfiles

namespace FlipProfilesChallenge

theorem cut (a b c w : Bool) :
    cross a c + cross b w ≤ cross a b + cross c w + 2 * cross b c := by sorry

theorem thinning (m v : ℕ → ℝ) (q : ℝ) (hq : 1/2 ≤ q) (hu : q ≤ 1)
    (hv : v 0 = 0) (hm : ∀ i, 0 ≤ m i) (hs : ∀ i, m (i+1) = q*m i)
    (hb : ∀ i, v (i+1) ≤ q^2*v i + 2*(1-q)*m i) (i : ℕ) :
    v i ≤ 4*m i := by sorry

theorem pivot {V : Type} (P Q : Finset V) (f : V → ℝ) (b c l : ℝ)
    (hc : P.card = Q.card) (hs : (∑ i ∈ P, f i) - (∑ i ∈ Q, f i) = l*(c-b)) :
    (∑ i ∈ P, ∑ j ∈ Q, change (f i) b c (f j)) =
      -2*(P.card:ℝ)*l*(b-c)^2 := by sorry

theorem energy {V : Type} [Fintype V] (G : V → V → ℝ) (u : V → ℝ) (d m : ℝ)
    (hs : ∀ i j, G i j = G j i) (hd : ∀ i, ∑ j, G i j = d)
    (hu : ∀ i, ∑ j, G i j*u j = m*u i) (hn : ∑ i, (u i)^2 = 1) :
    (∑ i, ∑ j, G i j*(u i-u j)^2) = 2*(d-m) := by sorry

theorem increment (a b c w : ℝ) (h : a^2+b^2+c^2+w^2 ≤ 1) :
    (change a b c w)^2 ≤ 4*(a^2+b^2+c^2+w^2) := by sorry

theorem transform (a x y : ℝ) (ha : 4 ≤ a) (hx : 0 ≤ x) (hy : -2 ≤ y) :
    (a/(a+x))^2*y - 2/a*y^2 ≤ scale a (x+y) - scale a x ∧
      |scale a (x+y) - scale a x| ≤ 2*|y| := by sorry

theorem lower (x z : ℕ → ℝ) (q b : ℝ) (hq : 0 ≤ q)
    (h : ∀ i, q*x i - (1-q)*b + z i ≤ x (i+1)) (t : ℕ) :
    q^t*x 0 - (1-q^t)*b + noise q z t ≤ x t := by sorry

theorem fluctuation {I : Type} [Fintype I] (p : I → ℝ) (z : I → ℕ → ℝ)
    (q v : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) (hv : 0 ≤ v)
    (ho : ∀ t, ∑ i, p i * noise q (z i) t * z i t = 0)
    (hb : ∀ t, ∑ i, p i * (z i t)^2 ≤ v) (t : ℕ) :
    (1-q) * (∑ i, p i * (noise q (z i) t)^2) ≤ v := by sorry

theorem witness {V : Type} (M : V → V) (hi : Function.Involutive M)
    (hf : ∀ x, M x ≠ x) (a b c w : V) (h : adj M a b) :
    legal M a b c w ↔ c = M a ∧ w = M b := by sorry

theorem classSum (A : ℕ → ℝ) (k n : ℕ) (h0 : A 0 ≤ 0)
    (hs : ∀ m : ℕ, m ≤ n → 0 < m → ∃ r : ℕ, 0 < r ∧ r ≤ m ∧ r ≤ k ∧
      A m ≤ (r:ℝ)*((r:ℝ)-1)/2 - ((m:ℝ)-r) + A (m-r)) :
    A n ≤ (n:ℝ)*((k:ℝ)-1)/2 := by sorry

theorem layer {I : Type} [Fintype I] (c a x : ℝ) (f : I → ℝ)
    (hx : x ≠ 0) (hm : ∀ i, |f i| ≤ |x|) (he : c*x = a*x + ∑ i, f i) :
    |c-a| ≤ (Fintype.card I:ℝ) := by sorry

theorem projection {I : Type} [Fintype I] (p u w f : I → ℝ) (r y e : ℝ)
    (hu : ∑ i, p i*(u i)^2 ≤ r)
    (hw : ∑ i, p i*w i*f i ≤ e)
    (hy : ∑ i, p i*(u i+w i)*f i = y) :
    (∑ i, p i*(u i-f i)^2) ≤ r + (∑ i, p i*(f i)^2) - 2*(y-e) := by sorry

theorem stability {I : Type} [Fintype I] (p D : I → ℝ) (X : I → ℕ)
    (f : ℕ → ℝ) (r : ℕ) (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, r ≤ i → 1 ≤ f i) :
    |deficit p D - ∑ k ∈ range r, atom p X k * loss (f k)| ≤
      ∑ i, p i * |D i - f (X i)| := by sorry

theorem profile {I : ℕ → Type} [∀ n, Fintype (I n)]
    (p D : ∀ n, I n → ℝ) (X : ∀ n, I n → ℕ)
    (f a : ℕ → ℝ) (r : ℕ) (hp : ∀ n i, 0 ≤ p n i)
    (hf : ∀ i, r ≤ i → 1 ≤ f i)
    (ha : ∀ k, Tendsto (fun n => atom (p n) (X n) k) atTop (𝓝 (a k)))
    (hd : Tendsto (fun n => ∑ i, p n i * |D n i - f (X n i)|) atTop (𝓝 0)) :
    Tendsto (fun n => deficit (p n) (D n)) atTop (𝓝 (∑ k ∈ range r, a k * loss (f k))) := by sorry

end FlipProfilesChallenge
