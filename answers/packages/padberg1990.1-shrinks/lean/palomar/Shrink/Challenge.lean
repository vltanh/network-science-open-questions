module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Shrink

variable {I : Type}

/-- Corollary 2.2 with a singleton witness, with the empty and full subsets. -/
def triangle (a b c x y : ℝ) : Prop :=
  (a ≤ c + x ∨ b ≤ c) ∧ (a ≤ c ∨ b ≤ c + y)

/-- The weighted star at the first endpoint. -/
def star (c : ℝ) (S : Finset I) (x : I → ℝ) := c + ∑ v ∈ S, x v

/-- Path bound for an edge of capacity c, using the other nodes in S. -/
def paths (c : ℝ) (S : Finset I) (x y : I → ℝ) := c + ∑ v ∈ S, min (x v) (y v)

/-- The path bound when a disjoint set of columns has been contracted. -/
def joined (c : ℝ) (S H : Finset I) (x y : I → ℝ) :=
  paths c S x y + min (∑ i ∈ H, x i) (∑ i ∈ H, y i)

/-- Half the boundary capacity less the edge to the distinguished node. -/
def gap (B : Finset I) (d h : I → ℝ) (e : ℝ) :=
  ((∑ i ∈ B, d i) - 2*e)/2 - ∑ i ∈ B, h i

end Shrink
-- END SHARED DEFINITIONS

open Shrink
open scoped Classical

namespace ShrinkChallenge

theorem witness (a b c x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    triangle a b c x y ↔ a ≤ c ∨ b ≤ c ∨ (a - x ≤ c ∧ b - y ≤ c) := by sorry

theorem shortfall (I : Type) (S : Finset I) (x y : I → ℝ) (c : ℝ) :
    paths c S x y = star c S x - ∑ i ∈ S, max (x i - y i) 0 := by sorry

theorem reject (I : Type) (S A : Finset I) (x y : I → ℝ) (c q t : ℝ)
    (ha : A ⊆ S) (hf : ∀ i ∈ A, t ≤ x i - y i)
    (hd : star c S x - q < A.card * t) : paths c S x y < q := by sorry

theorem accept (I : Type) (S B : Finset I) (x y : I → ℝ) (c q : ℝ)
    (hx : ∀ i ∈ S, x i ≤ 1) (hy : ∀ i ∈ S, 0 ≤ y i)
    (hb : ∀ i ∈ S, i ∉ B → 1 ≤ y i) (hd : q + B.card ≤ star c S x) :
    q ≤ paths c S x y := by sorry

theorem dominated (I : Type) (S : Finset I) (x y : I → ℝ) (c : ℝ)
    (h : ∀ i ∈ S, x i ≤ y i) : paths c S x y = star c S x := by sorry

theorem screen (I : Type) (S H A : Finset I) (x y : I → ℝ) (c q : ℝ)
    (hd : Disjoint S H) (ha : A ⊆ S ∪ H)
    (hx : ∀ i ∈ H, x i ≤ 1) (hy : ∀ i ∈ H, 0 ≤ y i)
    (ht : star c (S ∪ H) x - q + H.card < ∑ i ∈ A, (x i - y i)) :
    joined c S H x y < q := by sorry

theorem smallBlock (I : Type) (B : Finset I) (d h : I → ℝ) (e g s : ℝ)
    (hg : 0 < g) (hh : ∀ i ∈ B, d i/2 - h i ≤ g*s)
    (he : s ≤ B.card → g * (B.card : ℝ)^2 ≤ e)
    (hf : 0 < gap B d h e) : (B.card : ℝ) < s := by sorry

theorem merge (I : Type) (A B : Finset I) (d h : I → ℝ) (a b c : ℝ)
    (hd : Disjoint A B) (hx : gap A d h a ≤ c) (hy : gap B d h b ≤ c) :
    gap (A ∪ B) d h (a+b+c) ≤ min (gap A d h a) (gap B d h b) := by sorry

theorem permanent (I : Type) (B : Finset I) (d h k : I → ℝ) (e c : ℝ)
    (hh : ∀ i ∈ B, h i ≤ k i) (hp : gap B d h e ≤ c) : gap B d k e ≤ c := by sorry

theorem outside (a b c x y z w : ℝ)
    (ha : c+x < a) (hb : c+y < b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) :
    ¬triangle a b c x y ∧ (triangle a b c z w ↔ a-z ≤ c ∧ b-w ≤ c) := by sorry

theorem congestion (I : Type) [Fintype I] (f : I → I → ℝ) (r : I → I → I → ℝ)
    (u v : I) (D m : ℝ) (hm : 0 < m)
    (hr : ∀ i j k, r i j k * m ≤ f i j)
    (hs : ∀ i, (∑ j, f i j) + (∑ j, f j i) ≤ D) :
    (∑ j, (r u j v + r j u v + r v j u + r j v u)) ≤ 2 * D / m := by sorry

theorem locate (n lo hi : ℕ) (F : Finset ℕ)
    (hf : F ⊆ range n)
    (hs : ∀ t < lo, t ∈ F) (he : ∀ t < n, hi ≤ t → t ∉ F) :
    lo ≤ F.card ∧ F.card ≤ hi := by sorry

theorem envelope (I : Type) [Fintype I] (p x : I → ℝ) (G : Finset I)
    (a b M : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hg : ∀ i ∈ G, a ≤ x i ∧ x i ≤ b) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ M) :
    (∑ i ∈ G, p i) * a ≤ (∑ i, p i * x i) ∧
    (∑ i, p i * x i) ≤ (∑ i ∈ G, p i) * b + (∑ i ∈ Gᶜ, p i) * M := by sorry

theorem decay (I : Type) [Fintype I] (j : I → ℕ) (w : I → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * ((1-p) / ((j i+2).factorial : ℝ) + p / ((j i+3).factorial : ℝ))
      ≤ (1-2*p/3) * ∑ i, w i / ((j i+2).factorial : ℝ) := by sorry

theorem twoValues (I K : Type) (n s : ℕ) (F : Finset ℕ)
    (A : ℕ → Finset I) (S : ℕ → I → Finset K)
    (x y : ℕ → I → K → ℝ) (c : ℕ → I → ℝ) (q U L : ℝ)
    (hf : F ⊆ range n) (hs : s ≤ n)
    (hc : ∀ t < n, t ∈ F ↔ ∀ i ∈ A t, paths (c t i) (S t i) (x t i) (y t i) < q)
    (hr : ∀ t < s-1, ∀ i ∈ A t,
      star (c t i) (S t i) (x t i) ≤ q+U ∧
      U < ∑ k ∈ S t i, max (x t i k - y t i k) 0)
    (ha : ∀ t < n, s ≤ t → ∃ i ∈ A t,
      q+L ≤ star (c t i) (S t i) (x t i) ∧
      (∑ k ∈ S t i, max (x t i k - y t i k) 0) ≤ L) :
    F.card = s-1 ∨ F.card = s := by sorry

end ShrinkChallenge
