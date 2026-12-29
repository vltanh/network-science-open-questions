module

public import ActorMerge.Bands

public section
open Finset
open ActorMerge
open scoped Classical

namespace ActorMergeChallenge

theorem swaps {I X : Type} [Fintype I] [Fintype X] (p : I → X → ℝ)
    (r : I → Equiv.Perm X) (hp : ∀ i, ∑ x, p i x = 1) :
    ((∀ x, joint p x = joint p (fun i => r i (x i))) ↔
      (∀ i z, p i z = p i (r i z))) ∧
    ((∀ i z, p i z = p i (r i z)) ↔ (∀ b x, joint p x = joint p (flipSet r b x))) := by
  exact ActorMerge.swaps p r hp

theorem pairing {X : Type} [Fintype X] (p q : X → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    (∀ s t, p s * q t = p t * q s) ↔ p = q := by
  exact ActorMerge.pairing p q hp hq

theorem tilt {X : Type} (p q f : X → ℝ) (c : ℝ)
    (h : ∀ x, p x = c * q x * Real.exp (f x)) (s t : X) :
    p s * q t = Real.exp (f s - f t) * (p t * q s) := by
  exact ActorMerge.tilt p q f c h s t

theorem support {X : Type} [Fintype X] (p q f : X → ℝ) (c : ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (h : ∀ x, p x = c * q x * Real.exp (f x)) :
    p = q ↔ ∀ s t, q s ≠ 0 → q t ≠ 0 → f s = f t := by
  exact ActorMerge.support p q f c hp hq h

theorem reversal {X : Type} (p h f : X → ℝ) (r : Equiv.Perm X)
    (hh : ∀ x, h x = h (r x)) (hp : ∀ x, p x = h x * Real.exp (f x)) (s : X) :
    p s = Real.exp (f s - f (r s)) * p (r s) := by
  exact ActorMerge.reversal p h f r hh hp s

theorem diagonal (s : Bool × Bool) (ai bi aj bj : ℝ) :
    shared s ai bi aj bj - shared s.swap ai bi aj bj =
    profiles s (ai-aj) (bi-bj) - profiles s.swap (ai-aj) (bi-bj) := by
  exact ActorMerge.diagonal s ai bi aj bj

theorem signLaw {I : Type} [Fintype I] (u v : I → ℝ)
    (h : ∀ i, 0 < u i + v i) (b : I → Bool) :
    signMass u v b / (∑ x, signMass u v x) =
    signMass (fun i => u i / (u i + v i)) (fun i => v i / (u i + v i)) b := by
  exact ActorMerge.signLaw u v h b

theorem commonOdds {I : Type} [Fintype I] (u v : I → ℝ) {z : ℝ}
    (hz : 0 < z) (hv : ∀ i, 0 < v i) (h : ∀ i, u i = z * v i) (b : I → Bool) :
    signMass u v b / (∑ x, signMass u v x) = z ^ heads b / (1+z) ^ Fintype.card I := by
  exact ActorMerge.commonOdds u v hz hv h b

theorem rank {X : Type} [Fintype X] (p : X → ℝ) (T : X → ℤ) (s : Finset X)
    {q : ℝ} (hp : ∀ x, 0 ≤ p x) (hq : 0 ≤ q) :
    weight p (s.filter fun x => tail p T s x < q * weight p s) ≤ q * weight p s := by
  exact ActorMerge.rank p T s hp hq

theorem conditional {I X : Type} [Fintype X] [Fintype I]
    (p : X → ℝ) (T : X → ℤ) (g : X → I) {q : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : 0 ≤ q) :
    weight p (fail p T g q) ≤ q * weight p univ := by
  exact ActorMerge.conditional p T g hp hq

theorem simultaneous {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    (p : X → ℝ) (T : J → X → ℤ) (g : J → X → I) {q : ℝ}
    (hp : ∀ x, 0 ≤ p x) (h : weight p univ = 1) (hq : 0 ≤ q) :
    weight p (univ.biUnion fun j => fail p (T j) (g j) q) ≤ Fintype.card J * q := by
  exact ActorMerge.simultaneous p T g hp h hq

theorem monotone {X : Type} [Fintype X] (K : X → ℕ)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (k : ℕ) :
    (∑ x ∈ univ.filter (fun x => k ≤ K x), r ^ K x) * (∑ x, s ^ K x) ≤
      (∑ x ∈ univ.filter (fun x => k ≤ K x), s ^ K x) * (∑ x, r ^ K x) := by
  exact ActorMerge.monotone K hr hrs k

theorem grid (L H : ℝ → ℝ) (x q : ℝ)
    (hl : Antitone L) (hh : Monotone H) (lo : q ≤ L x) (hi : q ≤ H x) :
    (∀ z, H z < q → z < x) ∧ (∀ z, L z < q → x < z) := by
  exact ActorMerge.grid L H x q hl hh lo hi

theorem recession {I : Type} (x v t : I → ℝ) (h : Strip x t) :
    (∀ a : ℝ, 0 ≤ a → Strip (fun i => x i + a * v i) t) ↔ ∀ i, 0 ≤ v i := by
  exact ActorMerge.recession x v t h

end ActorMergeChallenge
