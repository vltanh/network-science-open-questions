module

public import PortParity.Transform

public section
open Finset
open PortParity
open scoped Classical

namespace PortParityChallenge

theorem portPair (s x : Bit) : s + x ≠ s + (x + 1) := by
  exact PortParity.portPair s x

theorem consecutive {E : Type} (A : ℕ → (E → Bit) → Bit)
    (δ : ℕ → Bit) (t : ℕ) (L : (E → Bit) →ₗ[Bit] (Fin t → Bit))
    (b : Fin t → Bit)
    (hL : ∀ x (i : Fin t), L x i = A (i.val+1) x - A i.val x)
    (hb : ∀ i : Fin t, b i = δ i.val - δ (i.val+1)) :
    evades A δ t ↔ ∃ x, L x = b := by
  exact PortParity.consecutive A δ t L b hL hb

theorem witness {E : Type} (A : ℕ → (E → Bit) → Bit)
    (δ : ℕ → Bit) (t : ℕ) (L : (E → Bit) →ₗ[Bit] (Fin t → Bit))
    (b : Fin t → Bit)
    (hL : ∀ x (i : Fin t), L x i = A (i.val+1) x - A i.val x)
    (hb : ∀ i : Fin t, b i = δ i.val - δ (i.val+1)) :
    ¬ evades A δ t ↔ ∃ f : (Fin t → Bit) →ₗ[Bit] Bit, f.comp L = 0 ∧ f b = 1 := by
  exact PortParity.witness A δ t L b hL hb

theorem xor (x y : Bit) : char (x+y) = char x * char y := by
  exact PortParity.xor x y

theorem orthogonal {E : Type} [Fintype E] (x : E → Bit) :
    (∑ y : E → Bit, char (dot x y)) =
      if x = 0 then (Fintype.card (E → Bit) : ℚ) else 0 := by
  exact PortParity.orthogonal x

theorem signProduct {E : Type} [Fintype E] (X : ℕ → E → Bit)
    (s : Finset ℕ) (y : E → Bit) :
    char (dot (∑ i ∈ s, X i) y) = ∏ i ∈ s, char (dot (X i) y) := by
  exact PortParity.signProduct X s y

theorem transform {E : Type} [Fintype E] (X : ℕ → E → Bit)
    (s : Finset ℕ) :
    (∑ y : E → Bit, ∏ i ∈ s, char (dot (X i) y)) =
      if ∑ i ∈ s, X i = 0 then (Fintype.card (E → Bit) : ℚ) else 0 := by
  exact PortParity.transform X s

theorem subsetSum (h : ℚ) (s : Finset ℕ) :
    (∑ u ∈ s.powerset.erase ∅, h^u.card) = (1+h)^s.card - 1 := by
  exact PortParity.subsetSum h s

theorem smallMoment (h : ℚ) (n : ℕ) (hh : 0 ≤ h) (hn : n*h ≤ 1/2) :
    (1+h)^n - 1 ≤ 2*n*h := by
  exact PortParity.smallMoment h n hh hn

theorem momentBound (h : ℚ) (s : Finset ℕ)
    (hh : 0 ≤ h) (hs : s.card*h ≤ 1/2) :
    (∑ u ∈ s.powerset.erase ∅, h^u.card) ≤ 2*s.card*h := by
  exact PortParity.momentBound h s hh hs

theorem quadratic (h : ℚ) (n : ℕ)
    (hh : 0 ≤ h) (hn : n*h ≤ 1/2) :
    (1+h)^n - 1 - n*h ≤ 2*(n*h)^2 := by
  exact PortParity.quadratic h n hh hn

end PortParityChallenge
