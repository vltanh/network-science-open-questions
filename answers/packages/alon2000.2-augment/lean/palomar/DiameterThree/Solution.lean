module

public import DiameterThree.Transfer

public section
open Finset
open DiameterThree
open scoped Classical

namespace DiameterThreeChallenge

theorem select (V : Type) [Fintype V] (H : SimpleGraph V) :
    ∃ X, Thin H X ∧ X.card = (ports H).card := by
  exact DiameterThree.select V H

theorem weighted (V : Type) [Fintype V] (H : SimpleGraph V)
    (c : V → ℕ) (M : ℕ) (hc : ∀ v, c v ≤ M) :
    Fintype.card V ≤ #H.edgeFinset + (ports H).card ∧
    traffic H c + 2*M^2*Fintype.card V ≤
      2*M*(∑ v, c v) + 2*M^2*(#H.edgeFinset + (ports H).card) := by
  exact DiameterThree.weighted V H c M hc

theorem coverage (V : Type) [Fintype V] (G H : SimpleGraph V) (D : ℕ)
    (X : Finset V) (hd : Bounded G D) (ht : Thin H X) (hr : Three (G ⊔ H)) :
    (∀ v, hits (G ⊔ H) X v ≤ D+1) ∧
    (∑ v, hits (G ⊔ H) X v) ≤ X.card*(D+1) ∧
    X.card^2 ≤ X.card + (D+1)^3*X.card + traffic H (hits (G ⊔ H) X) := by
  exact DiameterThree.coverage V G H D X hd ht hr

theorem upper (V : Type) [Fintype V] (G H : SimpleGraph V) (D : ℕ)
    (hd : Bounded G D) (hr : Three (G ⊔ H)) :
    Fintype.card V ≤ #H.edgeFinset + 1 + (D+3)*(D+1)^2 := by
  exact DiameterThree.upper V G H D hd hr

theorem smallSet (V : Type) [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hd : Bounded G D) (hr : Three G) :
    ∃ A, Dominates G A ∧ A.card ≤ (D+1)^2 := by
  exact DiameterThree.smallSet V G D hd hr

theorem lift (V : Type) [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hd : Bounded G D) (hr : Three G) (A : Finset V) (ha : Dominates G A) (k : ℕ) :
    Witness (Fintype.card V + k + 1) D (A.card + k) := by
  exact DiameterThree.lift V G D hd hr A ha k

theorem cube (q k : ℕ) (hq : 0 < q) : Witness (q^3+k+1) (3*q) (q^2+k) := by
  exact DiameterThree.cube q k hq

theorem refutation (C d₀ : ℕ) :
    ∃ D ≥ d₀, ∀ N : ℕ, ∃ n ≥ N, ∃ b, Witness n D b ∧ b+C*D^2 < n := by
  exact DiameterThree.refutation C d₀

theorem transfer (V : Type) [Fintype V] (G : SimpleGraph V) (d D n : ℕ)
    (hd : Bounded G d) (hr : Three G) (hle : d ≤ D) (hn : Fintype.card V < n) :
    ∃ b, Witness n D b ∧ b + Fintype.card V + 1 ≤ n + (d+1)^2 := by
  exact DiameterThree.transfer V G d D n hd hr hle hn

end DiameterThreeChallenge
