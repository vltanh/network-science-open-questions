module

public import ActorMerge.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ActorMerge

variable {V : Type}

private theorem marginal {I X : Type} [Fintype I] [Fintype X] (p : I → X → ℝ)
    (hp : ∀ i, ∑ z, p i z = 1) (i : I) (z : X) :
    (∑ x : I → X, if x i = z then joint p x else 0) = p i z := by
  let f (j : I) (t : X) := p j t * (if i = j then if t = z then (1:ℝ) else 0 else 1)
  have hi (j : I) : (∑ t, f j t) = if i = j then p j z else 1 := by
    by_cases h : i = j
    · subst j; simp [f]
    simp [f,h,hp]
  calc
    _ = ∑ x : I → X, ∏ j, f j (x j) := by
      refine sum_congr rfl fun x _ => ?_
      unfold f
      rw [prod_mul_distrib,prod_ite_eq]
      simp [joint]
    _ = ∏ j, ∑ t, f j t := (Fintype.prod_sum f).symm
    _ = _ := by simp [hi]

/-- For independent channels simultaneous reversal is equivalent to independent reversals. See `thm:swaps`. -/
theorem swaps {I X : Type} [Fintype I] [Fintype X] (p : I → X → ℝ)
    (r : I → Equiv.Perm X) (hp : ∀ i, ∑ x, p i x = 1) :
    ((∀ x, joint p x = joint p (fun i => r i (x i))) ↔
      (∀ i z, p i z = p i (r i z))) ∧
    ((∀ i z, p i z = p i (r i z)) ↔ (∀ b x, joint p x = joint p (flipSet r b x))) := by
  have forward (h : ∀ x, joint p x = joint p (fun i => r i (x i))) (i : I) (z : X) :
      p i z = p i (r i z) := by
    let q := fun i x => p i (r i x)
    have hq (j : I) : ∑ z, q j z = 1 := (Equiv.sum_comp (r j) (p j)).trans (hp j)
    change p i z = q i z
    rw [← marginal p hp,← marginal q hq]
    exact sum_congr rfl fun x _ => by split; exact h x; rfl
  constructor
  · refine ⟨forward,?_⟩
    intro h x
    exact prod_congr rfl fun i _ => h i _
  constructor
  · intro h b x
    refine prod_congr rfl fun i _ => ?_
    unfold flipSet
    split
    · exact h i _
    rfl
  intro h
  apply forward
  intro x
  simpa [show flipSet r (fun _ => true) x = (fun i => r i (x i)) from funext fun _ => rfl] using h (fun _ => true) x

/-- An outside matched pair is invariant under exchange precisely for equal laws. See `lem:pairing`. -/
theorem pairing {X : Type} [Fintype X] (p q : X → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    (∀ s t, p s * q t = p t * q s) ↔ p = q := by
  constructor
  · intro h
    funext s
    have hh := sum_congr (s₁:=univ) rfl (fun t _ => h s t)
    simpa [← mul_sum,← sum_mul,hp,hq] using hh
  intro he s t
  rw [he,mul_comm]

/-- Matched exchange cancels the common base measure and normalizing constant. See `lem:tilt`. -/
theorem tilt {X : Type} (p q f : X → ℝ) (c : ℝ)
    (h : ∀ x, p x = c * q x * Real.exp (f x)) (s t : X) :
    p s * q t = Real.exp (f s - f t) * (p t * q s) := by
  rw [h s,h t,Real.exp_sub]
  field_simp

/-- Under a common tilt, equality is equivalent to a constant score on the support. See `thm:support`. -/
theorem support {X : Type} [Fintype X] (p q f : X → ℝ) (c : ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (h : ∀ x, p x = c * q x * Real.exp (f x)) :
    p = q ↔ ∀ s t, q s ≠ 0 → q t ≠ 0 → f s = f t := by
  constructor
  · intro h' s t hs ht
    have hh := tilt p q f c h s t
    rw [h',mul_comm (q t)] at hh
    have hh' : Real.exp (f s - f t) = 1 := by
      apply mul_right_cancel₀ (mul_ne_zero hs ht)
      rwa [one_mul,eq_comm]
    have := Real.exp_injective (hh'.trans Real.exp_zero.symm)
    linarith
  intro he
  apply (pairing p q hp hq).mp
  intro s t
  by_cases hs : q s = 0
  · simp [h s,hs]
  by_cases ht : q t = 0
  · simp [h t,ht]
  simpa [he s t hs ht] using tilt p q f c h s t

/-- A symmetric base gives the reversal odds for the shared observation. See `lem:reversal`. -/
theorem reversal {X : Type} (p h f : X → ℝ) (r : Equiv.Perm X)
    (hh : ∀ x, h x = h (r x)) (hp : ∀ x, p x = h x * Real.exp (f x)) (s : X) :
    p s = Real.exp (f s - f (r s)) * p (r s) := by
  rw [hp s,hp (r s),hh s,Real.exp_sub]
  field_simp

/-- The internal dyad uses the same actor contrast on an antisymmetric direction. See `lem:diagonal`. -/
theorem diagonal (s : Bool × Bool) (ai bi aj bj : ℝ) :
    shared s ai bi aj bj - shared s.swap ai bi aj bj =
    profiles s (ai-aj) (bi-bj) - profiles s.swap (ai-aj) (bi-bj) := by
  rcases s with ⟨x,y⟩
  cases x <;> cases y <;> simp [shared,profiles] <;> ring

end ActorMerge
