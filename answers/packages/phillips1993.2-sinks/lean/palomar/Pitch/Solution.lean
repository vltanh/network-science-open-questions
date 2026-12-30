module

public import Pitch.Checks

public section
open Finset
open Pitch
open scoped Classical

namespace PitchChallenge

theorem weakDual {V E : Type} [Fintype V] [Fintype E]
    (u v : E → V) (p : V → ℝ) (a b f : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hf : ∀ e, -b e ≤ f e ∧ f e ≤ a e) :
    ∑ i, p i * delivery u v f i ≤ bill a b (fun e => p (v e) - p (u e)) := by
  exact Pitch.weakDual u v p a b f ha hb hf

theorem mixCriterion {I A : Type} [LinearOrder I] [Fintype I] [Fintype A]
    (x : I → ℝ) (y : A → I → ℝ) (w : A → ℝ)
    (hw : ∀ a, 0 < w a) (hs : ∑ a, w a = 1)
    (hc : ¬ earlier x (fun i => ∑ a, w a * y a i))
    (hl : ∀ a, ¬ earlier (y a) x) :
    ∀ a, y a = x := by
  exact Pitch.mixCriterion x y w hw hs hc hl

theorem lexSupport {I A : Type} [LinearOrder I] [Fintype I] [Fintype A]
    (x : I → ℝ) (y : A → I → ℝ) (w : A → ℝ)
    (hw : ∀ a, 0 < w a) (hs : ∑ a, w a = 1)
    (hc : ∀ i, ∑ a, w a * y a i ≤ x i)
    (hl : ∀ a, ¬ earlier (y a) x) :
    ∀ a, y a = x := by
  exact Pitch.lexSupport x y w hw hs hc hl

theorem blockPrice {I : Type} [Fintype I] (r w a : I → ℝ) (i j : I)
    (hw : ∀ k, 0 ≤ w k) (ha : ∀ k, 0 ≤ a k)
    (hs : ∑ k, w k = ∑ k, a k)
    (hl : ∀ k, r i ≤ r k) (hu : ∀ k, r k ≤ r j)
    (h : (∑ k, w k) - w i ≤ a j) :
    ∑ k, w k * r k ≤ ∑ k, a k * r k := by
  exact Pitch.blockPrice r w a i j hw ha hs hl hu h

theorem optimalSpend {E : Type} [Fintype E] (r d x y : E → ℝ) (B h : ℝ)
    (hh : 0 ≤ h)
    (hy : ∀ e, 0 ≤ y e ∧ y e ≤ d e) (hb : ∑ e, y e ≤ B)
    (ht : ∀ e, (h < r e → x e = d e) ∧ (r e < h → x e = 0))
    (hs : h = 0 ∨ ∑ e, x e = B) :
    ∑ e, r e * y e ≤ ∑ e, r e * x e := by
  exact Pitch.optimalSpend r d x y B h hh hy hb ht hs

theorem rigidity {E : Type} [Fintype E] (F : (E → ℝ) → Prop)
    (a b x q : E → ℝ) (ho : sparseOpt F a b x)
    (hs : inside x q) (hf : ∀ t : ℝ, F (fun e => x e + t * q e)) :
    q = 0 := by
  exact Pitch.rigidity F a b x q ho hs hf

theorem supportedRank {E I : Type} [Fintype E] [Fintype I]
    (F : (E → ℝ) → Prop) (a b x : E → ℝ) (ho : sparseOpt F a b x)
    (S : Submodule ℝ (E → ℝ)) (T : (E → ℝ) →ₗ[ℝ] (I → ℝ))
    (hs : ∀ q ∈ S, inside x q)
    (hf : ∀ q ∈ S, T q = 0 → ∀ t : ℝ, F (fun e => x e + t * q e)) :
    Module.finrank ℝ S ≤ Fintype.card I := by
  exact Pitch.supportedRank F a b x ho S T hs hf

theorem chainCount (b c m h : ℕ) (degree : 3*b ≤ 2*m)
    (rank : m+c ≤ h+b) : m+c ≤ 3*h := by
  exact Pitch.chainCount b c m h degree rank

theorem readings {E O : Type} [Fintype E] [Fintype O]
    (edge : O → E) (z : O → ℝ) (r : E → ℝ) :
    ∑ e, r e * collect edge z e = ∑ i, r (edge i) * z i := by
  exact Pitch.readings edge z r

theorem recover {E O : Type} [Fintype E] [Fintype O] (edge : O → E)
    (z x : O → ℝ) (d : E → ℝ) (a b : E → ℝ → ℝ)
    (hd : ∀ e, 0 ≤ d e) (ha : ∀ e, law (d e) (a e)) (hb : ∀ e, law (d e) (b e))
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ d (edge i)) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ d e) ∧
      (∑ e, y e) ≤ (∑ i, x i) ∧
      bill (fun e => a e (y e)) (fun e => b e (y e)) (collect edge z) ≤
        ∑ i, charge (a (edge i) (x i)) (b (edge i) (x i)) (z i) := by
  exact Pitch.recover edge z x d a b hd ha hb hx

theorem scaled {O : Type} [Fintype O] (x : O → ℝ) (r : O → ℕ)
    (L δ ε V C : ℝ) (hl : L ≤ V) (he : 0 ≤ ε)
    (hz : δ * Fintype.card O ≤ ε*L) (hx : ∑ i, x i = V)
    (hr : ∀ i, (r i : ℝ) * δ ≤ x i + δ)
    (hc : C ≤ ∑ i, (r i : ℝ) * δ) :
    C ≤ (1+ε)*V := by
  exact Pitch.scaled x r L δ ε V C hl he hz hx hr hc

theorem subsetCriterion {I : Type} [Fintype I] (d z : I → ℝ) (B : ℝ)
    (hd : ∀ i, 0 < d i) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ d i)
    (hb : ∑ i, z i ≤ B) :
    B ≤ ∑ i, max (2*z i-d i) 0 ↔
      (∑ i, z i = B) ∧ ∀ i, z i = 0 ∨ z i = d i := by
  exact Pitch.subsetCriterion d z B hd hz hb

end PitchChallenge
