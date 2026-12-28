module

public import CycleExpansion.Main

public section
open Finset
open scoped Classical
open CycleExpansion

namespace CycleExpansionChallenge

theorem cover {I E : Type} (s : Finset I) (t : Finset E) (U : E → Finset I)
    (D : ℕ) (hb : ∀ e ∈ t, (U e).card ≤ D)
    (h : ∀ i ∈ s, ∃ e ∈ t, i ∈ U e) : s.card ≤ D*t.card := by
  exact CycleExpansion.cover s t U D hb h

theorem packing {I : Type} (s : Finset I) (B : I → Finset I)
    (D : ℕ) (hb : ∀ i ∈ s, (B i).card ≤ D)
    (hi : ∀ i, i ∈ B i) (hs : ∀ i j, i ∈ B j → j ∈ B i) :
    ∃ t ⊆ s, separated B t ∧ s.card ≤ D*t.card := by
  exact CycleExpansion.packing s B D hb hi hs

theorem arrows {I : Type} (s : Finset I) (l : I → ℕ) (n : ℕ) :
    n.descFactorial (∑ i ∈ s, l i) ≤ ∏ i ∈ s, n.descFactorial (l i) := by
  exact CycleExpansion.arrows s l n

theorem exponential {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (N : Ω → ℕ)
    (D : ℕ) (C x : ℝ) (hp : ∀ ω, 0 ≤ p ω) (hd : 0 < D)
    (hc : 0 ≤ C) (hx : 1 ≤ x) (ht : packingTail p N D C) :
    (∑ ω, p ω * x^(N ω)) ≤ x^D * Real.exp (C*x^D) := by
  exact CycleExpansion.exponential p N D C x hp hd hc hx ht

theorem omitted {I : Type} (s : Finset I) (z : I → ℂ) (L : ℕ) (x : ℝ)
    (hx : 1 ≤ x) (hz : ∀ i ∈ s, ‖z i - 1‖ ≤ x) :
    ‖(∏ i ∈ s, z i) - partialMarks s z L‖ ≤
      if L ≤ s.card then (2*x)^s.card else 0 := by
  exact CycleExpansion.omitted s z L x hx hz

theorem truncation {Ω I : Type} [Fintype Ω] (p : Ω → ℝ) (S : Ω → Finset I)
    (z : I → ℂ) (F : Ω → ℂ) (D L : ℕ) (C x A M : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hd : 0 < D) (hc : 0 ≤ C)
    (hx : 1 ≤ x) (ha : 1 ≤ A) (hm : 0 ≤ M)
    (ht : packingTail p (fun ω => (S ω).card) D C)
    (hz : ∀ i, ‖z i - 1‖ ≤ x) (hf : ∀ ω, ‖F ω‖ ≤ M) :
    A^L * ‖∑ ω, (p ω : ℂ) * F ω *
        ((∏ i ∈ S ω, z i) - partialMarks (S ω) z L)‖ ≤
      M * ((A*(2*x))^D * Real.exp (C*(A*(2*x))^D)) := by
  exact CycleExpansion.truncation p S z F D L C x A M hp hd hc hx ha hm ht hz hf

theorem rankBound (v e c a t : ℕ) (ho : e = v+a) (hc : c ≤ a+1)
    (ht : t+v = e+c) : t ≤ 2*a+1 := by
  exact CycleExpansion.rankBound v e c a t ho hc ht

theorem decorations {I E : Type} (s : Finset I) (t : Finset E) (U : E → Finset I)
    (D a : ℕ) (hb : ∀ e ∈ t, (U e).card ≤ D) (ht : t.card ≤ 2*a+1)
    (h : ∀ i ∈ s, ∃ e ∈ t, i ∈ U e) : s.card ≤ D*(2*a+1) := by
  exact CycleExpansion.decorations s t U D a hb ht h

theorem poisson (w : ℂ) (b : ℕ) :
    HasSum (fun j : ℕ => (j.descFactorial b:ℂ)*w^j/(j.factorial:ℂ))
      (w^b * Complex.exp w) := by
  exact CycleExpansion.poisson w b

theorem gap {I : Type} [Finite I] (f : (I → ℕ) → ℝ) (s : ℝ) (h : Antitone f) :
    ∃ t < s, ∀ l, f l < s → f l ≤ t := by
  exact CycleExpansion.gap f s h

theorem windows (F : ℕ → ℝ) (a C : ℝ) (s : ℕ) (hs : 0 < s) (ha : 0 ≤ a)
    (hi : ∀ k < s, F k ≤ C*a^k)
    (ht : ∀ k, F (s+k) ≤ a^s * F k) :
    ∀ k, F k ≤ C*a^k := by
  exact CycleExpansion.windows F a C s hs ha hi ht

theorem repeats (s : ℝ) (a l : ℕ) (hs : 1 ≤ s) (ha : 2 ≤ a) :
    (s^2)^l ≤ s^(a*l) := by
  exact CycleExpansion.repeats s a l hs ha

theorem firstOrder (q s : ℝ) (b : ℕ) (f : ℕ → ℝ)
    (hs : 0 < s) (hq : s < q) (hf : small s b (step q f)) :
    ∃ c : ℝ, small s b (fun k => f k - q^k*c) := by
  exact CycleExpansion.firstOrder q s b f hs hq hf

theorem primitive (c : ℕ → ℝ) (q u : ℝ) (p k : ℕ) :
    newton (fun i => if i = 0 then u else c (i-1)/q) (p+1) (k+1) -
      newton (fun i => if i = 0 then u else c (i-1)/q) (p+1) k = newton c p k / q := by
  exact CycleExpansion.primitive c q u p k

theorem principal (q s : ℝ) (b p : ℕ) (f : ℕ → ℝ)
    (hs : 0 < s) (hq : s < q) (hf : small s b ((step q)^[p] f)) :
    ∃ c : ℕ → ℝ, small s b (fun k => f k - q^k*newton c p k) := by
  exact CycleExpansion.principal q s b p f hs hq hf

end CycleExpansionChallenge
