module

public import DiameterThree.Transfer
public import DiameterThree.CoreLimit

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

theorem mooreBound (V : Type) [Fintype V] (G H : SimpleGraph V) (D : ℕ)
    (hD : 7 ≤ D) (hd : Bounded G D) (hr : Three (G ⊔ H)) :
    Fintype.card V ≤ #H.edgeFinset + moore D := by
  exact DiameterThree.mooreBound V G H D hD hd hr

theorem excessBound (V : Type) [Fintype V] (G H : SimpleGraph V) (D : ℕ)
    (hD : 7 ≤ D) (hd : Bounded G D) (hr : Three (G ⊔ H)) :
    let t := Fintype.card V - moore D
    t * D^2 ≤ (t + 4*D) * (#H.edgeFinset + moore D - Fintype.card V) + 16*D*t := by
  exact DiameterThree.excessBound V G H D hD hd hr

theorem spokesTransfer (V : Type) [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hD : 2 ≤ D) (hd : Bounded G D) (hr : Three G) (ho : 2 ≤ Fintype.card V)
    (o : V) (B : Finset V) (hb : Spokes G o B) (k : ℕ) :
    ConnectedWitness (Fintype.card V + k) D (B.card + k) := by
  exact DiameterThree.spokesTransfer V G D hD hd hr ho o B hb k

theorem connectedTransfer (V : Type) [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hD : 2 ≤ D) (hd : Bounded G D) (hr : Three G) (ho : 2 ≤ Fintype.card V) (k : ℕ) :
    ConnectedWitness (Fintype.card V + k) D (D*(D-1) + k) := by
  exact DiameterThree.connectedTransfer V G D hD hd hr ho k

theorem connectedCube (q k : ℕ) (hq : 2 ≤ q) :
    ExactWitness (q^3 + k) (3*(q-1)) ((q-1)^2 + k) := by
  exact DiameterThree.connectedCube q k hq

theorem extremal (n D : ℕ) (hD : 7 ≤ D) (hn : coreOrder D ≤ n) :
    coreOrder D - D*(D-1) ≤ savings ConnectedWitness n D ∧
    savings ConnectedWitness n D ≤ savings Witness n D ∧
    savings Witness n D ≤ min n (moore D) := by
  exact DiameterThree.extremal n D hD hn

theorem uniformAsymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀, ∀ D ≥ D₀, ∀ n : ℕ, 0 < n →
      (1 - ε) * (min n (D^3) : ℕ) ≤ (savings ConnectedWitness n D : ℝ) ∧
      savings ConnectedWitness n D ≤ savings Witness n D ∧
      savings Witness n D ≤ min n (moore D) := by
  exact DiameterThree.uniformAsymptotic ε hε

theorem quadraticImpossible (C : ℝ) :
    ∃ D₀, ∀ D ≥ D₀, ∀ n ≥ D^3, ∃ b, ExactWitness n D b ∧
      (b : ℝ) + C * (D:ℝ)^2 < n := by
  exact DiameterThree.quadraticImpossible C

end DiameterThreeChallenge
