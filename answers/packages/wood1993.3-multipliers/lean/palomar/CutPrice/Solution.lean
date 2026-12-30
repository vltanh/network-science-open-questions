module

public import CutPrice.Bound

public section
open Finset
open CutPrice
open scoped Classical

namespace CutPriceChallenge

theorem paths {P E : Type} [DecidableEq E] (p : Finset P) (arcs : P → Finset E)
    (c : P → ℕ) (r β γ : E → ℕ) (R a : ℕ) (x : ℚ) (hx : 0 ≤ x)
    (indep : (p : Set P).PairwiseDisjoint arcs)
    (cheap : ∀ i ∈ p, ∀ e ∈ arcs i, c i ≤ r e)
    (cross : ∀ i ∈ p, ∃ e ∈ arcs i, 1 ≤ a + β e + γ e)
    (budget : (∑ e ∈ p.biUnion arcs, r e * γ e) ≤ R) :
    let b := ⌈score c R x p⌉₊
    b ≤ b * a + ∑ e ∈ p.biUnion arcs, β e := by
  exact CutPrice.paths p arcs c r β γ R a x hx indep cheap cross budget

theorem uniform (k d R : ℕ) (hd : 0 < d) (a x : ℚ)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hv : a ≤ x * d) :
    k * a - x * R ≤ max 0 ((k : ℚ) - threshold d * R) := by
  exact CutPrice.uniform k d R hd a x ha hu hv

theorem estimate {E : Type} [DecidableEq E] (c : E → ℕ) (R : ℕ)
    (x : ℚ) {A C : Finset E} (h : A ⊆ C) :
    score c R x C ≤ ((C \ A).card : ℚ) + x * ((spend c A : ℚ) - R) := by
  exact CutPrice.estimate c R x h

theorem affordable {E : Type} [DecidableEq E] {c : E → ℕ} {R : ℕ} {C : Finset E}
    (low : spend c C ≤ R) (x : ℚ) (hx : 0 ≤ x) : ⌈score c R x C⌉₊ = 0 := by
  exact CutPrice.affordable low x hx

theorem optimum {E : Type} [DecidableEq E] {c : E → ℕ} {R d : ℕ} {C L : Finset E}
    (s : Split c R C L d) :
    (∀ x : ℚ, score c R x C ≤ score c R (threshold d) C) ∧
    ⌈score c R (threshold d) C⌉₊ = (C \ L).card ∧
    Survives c R C (C \ L).card := by
  exact CutPrice.optimum s

theorem valid {E : Type} [DecidableEq E] {c : E → ℕ} {R : ℕ}
    {D : Finset (Finset E)} {x b : ℚ} (hx : 0 ≤ x) (h : Certifies c R D x b)
    {C : Finset E} (hc : C ∈ D) : Survives c R C ⌈b⌉₊ := by
  exact CutPrice.valid hx h hc

theorem bound {E : Type} [DecidableEq E] {c : E → ℕ} {R K u : ℕ}
    {C : Finset E} (pos : ∀ i ∈ C, 0 < c i)
    (surv : Survives c R C K) (size : K + u ≤ C.card)
    (x : ℚ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    min (x * K) ((K : ℚ) - x * ((R : ℚ) - u)) ≤ score c R x C := by
  exact CutPrice.bound pos surv size x hx hu

theorem common {E : Type} [DecidableEq E] {c : E → ℕ} {R K u : ℕ}
    {D : Finset (Finset E)} (k : 0 < K) (ur : u ≤ R)
    (pos : ∀ C ∈ D, ∀ i ∈ C, 0 < c i)
    (surv : ∀ C ∈ D, Survives c R C K) (size : ∀ C ∈ D, K + u ≤ C.card) :
    Certifies c R D (price K R u) (guarantee K R u) := by
  exact CutPrice.common k ur pos surv size

theorem sharp {E : Type} [DecidableEq E] {c : E → ℕ} {R K u : ℕ}
    {D : Finset (Finset E)} (k : 0 < K) (ur : u ≤ R)
    {A B T : Finset E} (a : A ∈ D) (b : B ∈ D)
    (ca : spend c A = R + K) (tb : T ⊆ B) (ct : spend c T = u)
    (bt : (B \ T).card = K)
    {x z : ℚ} (h : Certifies c R D x z) :
    z ≤ guarantee K R u := by
  exact CutPrice.sharp k ur a b ca tb ct bt h

end CutPriceChallenge
