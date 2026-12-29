module

public import Shrink.Threshold

public section
open Finset
open Shrink
open scoped Classical

namespace ShrinkChallenge

theorem witness (a b c x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    triangle a b c x y ↔ a ≤ c ∨ b ≤ c ∨ (a - x ≤ c ∧ b - y ≤ c) := by
  exact Shrink.witness a b c x y hx hy

theorem shortfall (I : Type) (S : Finset I) (x y : I → ℝ) (c : ℝ) :
    paths c S x y = star c S x - ∑ i ∈ S, max (x i - y i) 0 := by
  exact Shrink.shortfall I S x y c

theorem reject (I : Type) (S A : Finset I) (x y : I → ℝ) (c q t : ℝ)
    (ha : A ⊆ S) (hf : ∀ i ∈ A, t ≤ x i - y i)
    (hd : star c S x - q < A.card * t) : paths c S x y < q := by
  exact Shrink.reject I S A x y c q t ha hf hd

theorem accept (I : Type) (S B : Finset I) (x y : I → ℝ) (c q : ℝ)
    (hx : ∀ i ∈ S, x i ≤ 1) (hy : ∀ i ∈ S, 0 ≤ y i)
    (hb : ∀ i ∈ S, i ∉ B → 1 ≤ y i) (hd : q + B.card ≤ star c S x) :
    q ≤ paths c S x y := by
  exact Shrink.accept I S B x y c q hx hy hb hd

theorem dominated (I : Type) (S : Finset I) (x y : I → ℝ) (c : ℝ)
    (h : ∀ i ∈ S, x i ≤ y i) : paths c S x y = star c S x := by
  exact Shrink.dominated I S x y c h

theorem screen (I : Type) (S H A : Finset I) (x y : I → ℝ) (c q : ℝ)
    (hd : Disjoint S H) (ha : A ⊆ S ∪ H)
    (hx : ∀ i ∈ H, x i ≤ 1) (hy : ∀ i ∈ H, 0 ≤ y i)
    (ht : star c (S ∪ H) x - q + H.card < ∑ i ∈ A, (x i - y i)) :
    joined c S H x y < q := by
  exact Shrink.screen I S H A x y c q hd ha hx hy ht

theorem smallBlock (I : Type) (B : Finset I) (d h : I → ℝ) (e g s : ℝ)
    (hg : 0 < g) (hh : ∀ i ∈ B, d i/2 - h i ≤ g*s)
    (he : s ≤ B.card → g * (B.card : ℝ)^2 ≤ e)
    (hf : 0 < gap B d h e) : (B.card : ℝ) < s := by
  exact Shrink.smallBlock I B d h e g s hg hh he hf

theorem merge (I : Type) (A B : Finset I) (d h : I → ℝ) (a b c : ℝ)
    (hd : Disjoint A B) (hx : gap A d h a ≤ c) (hy : gap B d h b ≤ c) :
    gap (A ∪ B) d h (a+b+c) ≤ min (gap A d h a) (gap B d h b) := by
  exact Shrink.merge I A B d h a b c hd hx hy

theorem permanent (I : Type) (B : Finset I) (d h k : I → ℝ) (e c : ℝ)
    (hh : ∀ i ∈ B, h i ≤ k i) (hp : gap B d h e ≤ c) : gap B d k e ≤ c := by
  exact Shrink.permanent I B d h k e c hh hp

theorem outside (a b c x y z w : ℝ)
    (ha : c+x < a) (hb : c+y < b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) :
    ¬triangle a b c x y ∧ (triangle a b c z w ↔ a-z ≤ c ∧ b-w ≤ c) := by
  exact Shrink.outside a b c x y z w ha hb hx hy hz hw

theorem congestion (I : Type) [Fintype I] (f : I → I → ℝ) (r : I → I → I → ℝ)
    (u v : I) (D m : ℝ) (hm : 0 < m)
    (hr : ∀ i j k, r i j k * m ≤ f i j)
    (hs : ∀ i, (∑ j, f i j) + (∑ j, f j i) ≤ D) :
    (∑ j, (r u j v + r j u v + r v j u + r j v u)) ≤ 2 * D / m := by
  exact Shrink.congestion I f r u v D m hm hr hs

theorem locate (n lo hi : ℕ) (F : Finset ℕ)
    (hf : F ⊆ range n)
    (hs : ∀ t < lo, t ∈ F) (he : ∀ t < n, hi ≤ t → t ∉ F) :
    lo ≤ F.card ∧ F.card ≤ hi := by
  exact Shrink.locate n lo hi F hf hs he

theorem envelope (I : Type) [Fintype I] (p x : I → ℝ) (G : Finset I)
    (a b M : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hg : ∀ i ∈ G, a ≤ x i ∧ x i ≤ b) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ M) :
    (∑ i ∈ G, p i) * a ≤ (∑ i, p i * x i) ∧
    (∑ i, p i * x i) ≤ (∑ i ∈ G, p i) * b + (∑ i ∈ Gᶜ, p i) * M := by
  exact Shrink.envelope I p x G a b M hp hg hx

theorem decay (I : Type) [Fintype I] (j : I → ℕ) (w : I → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * ((1-p) / ((j i+2).factorial : ℝ) + p / ((j i+3).factorial : ℝ))
      ≤ (1-2*p/3) * ∑ i, w i / ((j i+2).factorial : ℝ) := by
  exact Shrink.decay I j w p hp hw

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
    F.card = s-1 ∨ F.card = s := by
  exact Shrink.twoValues I K n s F A S x y c q U L hf hs hc hr ha

end ShrinkChallenge
