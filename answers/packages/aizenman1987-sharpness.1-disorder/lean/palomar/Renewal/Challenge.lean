module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Renewal

/-- Sets of the prescribed size whose cells have a common color. -/
def groups {I J : Type} (S : Finset I) (c : I → J) (k : ℕ) : Finset (Finset I) :=
  (S.powersetCard k).filter (fun t => ∃ j, ∀ i ∈ t, c i = j)

/-- Stretched exponential scale of a volume tail, on the logarithmic scale. -/
def stretched (q : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ b c : ℝ, 0 < b → b < a → a < c →
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-((n : ℝ) ^ c)) ≤ q n ∧ q n ≤ Real.exp (-((n : ℝ) ^ b))

end Renewal
-- END SHARED DEFINITIONS

open Renewal
open scoped Classical

namespace RenewalChallenge

theorem density {I : Type} [Fintype I] (w f : I → ℝ) (a : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hf : ∀ i, f i ≤ 1) (he : 2*a ≤ ∑ i, w i * f i) :
    a ≤ ∑ i ∈ univ.filter (fun i => a ≤ f i), w i := by sorry

theorem averaged {I : Type} [Fintype I] (w u v : I → ℝ) (N s : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hn : 0 ≤ N) (hs : 0 ≤ s)
    (hi : ∑ i, w i * (u i ^ s * v i ^ s) =
      (∑ i, w i * u i ^ s) * (∑ i, w i * v i ^ s)) :
    (∑ i ∈ univ.filter (fun i => N ≤ u i * v i), w i) * N ^ s ≤
      (∑ i, w i * u i ^ s) * (∑ i, w i * v i ^ s) := by sorry

theorem walls {I : Type} (S : Finset I) (d w : I → ℝ) (M E D : ℝ)
    (hm : 0 ≤ M) (hw : ∀ i ∈ S, 1 ≤ w i)
    (hd : ∀ i ∈ S, d i ≤ 2 * w i + M)
    (ht : D ≤ E + ∑ i ∈ S, d i) :
    D - E ≤ (2 + M) * ∑ i ∈ S, w i := by sorry

theorem crossing {I : Type} (S : Finset I) (p w : I → ℝ) (c m : ℝ)
    (hc : 0 ≤ c) (hm : m ≤ ∑ i ∈ S, w i) (hp : ∀ i ∈ S, 0 ≤ p i)
    (hb : ∀ i ∈ S, p i ≤ Real.exp (-(c * w i))) :
    ∏ i ∈ S, p i ≤ Real.exp (-(c * m)) := by sorry

theorem mesh {I J Ω : Type} [Fintype J] [Nonempty J]
    (S : Finset I) (c : I → J) (A : Finset Ω) (w : Ω → ℝ)
    (E : Ω → Finset I) (k : ℕ) (p : ℝ)
    (hw : ∀ x ∈ A, 0 ≤ w x) (he : ∀ x ∈ A, E x ⊆ S)
    (hk : ∀ x ∈ A, Fintype.card J * k ≤ (E x).card)
    (hp : 0 ≤ p)
    (hb : ∀ t ∈ groups S c k, (∑ x ∈ A.filter (fun x => t ⊆ E x), w x) ≤ p^k) :
    ∑ x ∈ A, w x ≤ ((S.card : ℝ) * p)^k := by sorry

theorem moments (q : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (hq : stretched q a)
    (m : ℕ) : Summable (fun n : ℕ => (n : ℝ)^m * q n) := by sorry

theorem slower (q : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (hb : a < 1)
    (hq : stretched q a) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.exp (-(c*n)) < q n := by sorry

end RenewalChallenge
