module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ThetaCube

def Avoid {V : Type} {k : ℕ} (R : V → V → Prop) (x : Fin k → V) : Prop :=
  ∀ i j, ¬ R (x i) (x j)

def words {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V) (k : ℕ) :=
  univ.filter (fun x : Fin k → V => (∀ i, x i ∈ S) ∧ Avoid R x)

def keep {V : Type} (R : V → V → Prop) (S : Finset V) (x : V) :=
  S.filter (fun y => ¬ R x y)

def thinning {V : Type} (R : V → V → Prop) (b : ℕ) (q : ℝ) : Prop :=
  ∀ S : Finset V, b < S.card → ∃ x ∈ S, ((keep R S x).card : ℝ) ≤ q * S.card

def anyEdge {V : Type} (R : V → V → Prop) (m : ℕ)
    (x y : Fin m → V) : Prop := ∃ t, R (x t) (y t)

def pairing {I : Type} [Fintype I] (u v : I → ℝ) := ∑ i, u i * v i

def tensor {V I : Type} {m : ℕ} (u : V → I → ℝ) (x : Fin m → V) (z : Fin m → I) :=
  ∏ t, u (x t) (z t)

def nbr {V : Type} (M : V → V → ℝ) (S : Finset V) (i : V) :=
  S.filter (fun j => i ≠ j ∧ M i j ≠ 0)

def free {V : Type} (M : V → V → ℝ) : ℕ → Finset V → Prop
  | 0, _ => False
  | k+1, S => ∀ i ∈ S, free M k (nbr M S i)

def deficit (d : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, d^(i+2)

end ThetaCube
-- END SHARED DEFINITIONS

open ThetaCube
open scoped Classical

namespace ThetaCubeChallenge

theorem frequencies (J : ℕ) (a e : ℝ) (z : ℕ → ℝ) (h : -(a^2)/4 ≤ e)
    (hz : ∀ j < J, -(2*a^2)*(1/16 : ℝ)^(j+1) ≤ z j) :
    a^2/2 ≤ a^2 + e + ∑ j ∈ range J, z j := by sorry

theorem smallKeep {V : Type} (R : V → V → Prop) (b : ℕ) (q : ℝ)
    (ht : thinning R b (2*q-1)) (hq : 0 ≤ q) (S : Finset V) :
    ∃ L ⊆ S, ((L.card : ℝ) ≤ q*S.card ∨ L.card ≤ b) ∧
      ∀ x ∈ S, x ∉ L → ((keep R S x).card : ℝ) ≤ q*S.card := by sorry

theorem wordBound {V : Type} [Fintype V] (R : V → V → Prop)
    (b c k t : ℕ) (q : ℝ) (ht : thinning R b (2*q-1)) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hc : Fintype.card V ≤ b*c) (S : Finset V) (hs : q^t * S.card ≤ (b : ℝ)) :
    (words R S k).card ≤ b^k * (1+k*c)^t := by sorry

theorem productCount {V : Type} [Fintype V] (R : V → V → Prop) (m k : ℕ) :
    (words (anyEdge R m) univ k).card ≤ (words R univ k).card ^ m := by sorry

theorem sample {V : Type} [Fintype V] (R : V → V → Prop) (k n : ℕ)
    (h : n^k * ((words R univ k).card * Fintype.card V ^ (n-k)) < Fintype.card V ^ n) :
    ∃ f : Fin n → V, ∀ g : Fin k → Fin n, Function.Injective g →
      ∃ i j, R (f (g i)) (f (g j)) := by sorry

theorem powerPair {V I : Type} [Fintype I] (u : V → I → ℝ) (m : ℕ)
    (x y : Fin m → V) :
    pairing (tensor u x) (tensor u y) = ∏ t, pairing (u (x t)) (u (y t)) := by sorry

theorem construction {V I : Type} [Fintype V] [Fintype I]
    (R : V → V → Prop) (u : V → I → ℝ) (h : I → ℝ) (a : ℝ)
    (hn : ∀ v, pairing (u v) (u v) = 1) (hh : pairing h h = 1)
    (ha : ∀ v, pairing h (u v) = a) (he : ∀ v w, R v w → pairing (u v) (u w) = 0)
    (b c k t m n : ℕ) (q : ℝ) (ht : thinning R b (2*q-1)) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hc : Fintype.card V ≤ b*c) (hs : q^t * Fintype.card V ≤ (b : ℝ))
    (hw : n^k * ((b^k * (1+k*c)^t)^m * (Fintype.card V ^ m) ^ (n-k)) <
      (Fintype.card V ^ m)^n) :
    ∃ (U : Fin n → (Fin m → I) → ℝ) (H : (Fin m → I) → ℝ),
      pairing H H = 1 ∧ (∀ i, pairing (U i) (U i) = 1) ∧
      (∀ i, pairing H (U i) = a^m) ∧
      (∀ g : Fin k → Fin n, Function.Injective g →
        ∃ i j, i ≠ j ∧ pairing (U (g i)) (U (g j)) = 0) ∧
      ∑ i, pairing H (U i)^2 = (n : ℝ)*(a^2)^m := by sorry

theorem cubic {V : Type} (S : Finset V) (M : V → V → ℝ) (a : V → ℝ)
    (hs : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = 1)
    (ht : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      M i j * M i k * M j k = 0) :
    (∑ i ∈ S, a i * ((∑ j ∈ S, ∑ k ∈ S,
         a j * a k * M i j * M i k * M j k) -
         3*a i*(∑ j ∈ S, a j * (M i j)^2) + (3/2*a i)^2)) =
      (∑ i ∈ S, a i^3)/4 := by sorry

theorem direction {V : Type} (S : Finset V) (a w b : V → ℝ) (d Y : ℝ) (hD : 0 ≤ d)
    (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ d)
    (hw : Y = ∑ i ∈ S, a i * (w i)^2)
    (hb : Y^2 ≤ ∑ i ∈ S, a i * w i * b i) :
    (max (Y-3/2*d) 0)^3 ≤ ∑ i ∈ S, a i * (b i - 3/2*a i*w i)^2 := by sorry

theorem optimize (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^3+y^3 ≤ x/4) :
    432*(x*y)^3 ≤ 1 := by sorry

theorem split {V : Type} (M : V → V → ℝ) (a : V → ℝ) (S : Finset V) (k : ℕ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hm : ∀ i j, M i j = M j i)
    (hd : ∀ i, M i i = 1) :
    (∑ i ∈ S, ∑ j ∈ S, a i^(k+1) * a j^(k+1) * |M i j|) ≤
    ∑ i ∈ S, a i^(k+2) * (a i^k + ∑ j ∈ nbr M S i, a j^k * |M i j|) := by sorry

theorem propagate {V : Type} (M : V → V → ℝ) (a : V → ℝ) (S : Finset V)
    (d B : ℝ) (hd : 0 ≤ d) (hb : 0 ≤ B) (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ d)
    (hm : ∀ i j, M i j = M j i) (hu : ∀ i, M i i = 1)
    (hP : ∀ (T : Finset V), T ⊆ S → ∀ k : ℕ,
      (∑ i ∈ T, a i^(k+2))^2 ≤ ∑ i ∈ T, ∑ j ∈ T, a i^(k+1) * a j^(k+1) * |M i j|)
    (hQ : ∀ (T : Finset V), T ⊆ S → ∀ (k : ℕ) (v : V),
      (∑ i ∈ T, a i^(k+1) * |M v i|)^2 ≤
        ∑ i ∈ T, ∑ j ∈ T, a i^(k+1) * a j^(k+1) * |M i j|)
    (h3 : ∀ T ⊆ S, free M 3 T → ∀ v ∈ S, (∑ i ∈ T, a i^2 * |M v i|) ≤ B)
    (l : ℕ) (hf : free M (l+4) S) :
    (∑ i ∈ S, a i^(l+4)) ≤ B + deficit d (l+1) := by sorry

theorem hexagon {V : Type} [Fintype V] (X E : V → V → ℝ) (s : ℝ)
    (hs : 0 < s) (ht : (∑ i, X i i) = 1)
    (hd : ∀ i, E i i = 1)
    (he : ∀ i j, i ≠ j → X i j ≠ 0 → E i j = -1/s)
    (hp : 0 ≤ ∑ i, ∑ j, X i j * E i j) :
    (∑ i, ∑ j, X i j) ≤ 1+s := by sorry

end ThetaCubeChallenge
