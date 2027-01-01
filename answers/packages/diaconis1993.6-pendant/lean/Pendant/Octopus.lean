module

public import Pendant.OctopusSum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant.Octopus

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Put the negative of the total leaf weight at the hub. -/
def center (x : V) (a : V → ℝ) (i : V) := a i - if x = i then ∑ j, a j else 0

lemma center_sum (x : V) (a : V → ℝ) : ∑ i, center x a i = 0 := by
  simp [center, sum_sub_distrib]

lemma weight_center (x : V) (a g : V → ℝ) :
    weight (center x a) g = weight a (fun i => g i - g x) := by
  simp [weight, center, sub_mul, mul_sub, ite_mul, sum_sub_distrib, ← sum_mul]

lemma quad_center (r : ℕ) (f : Finset V → ℝ) (x : V) (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) :
    quad (center x a) (pairing r f) ≤ 0 := by
  simp only [quad, weight_center, ← weight_sub]
  refine weight_nonpos ha fun i => weight_nonpos ha fun j =>
    weight_nonpos ha fun k => weight_nonpos ha fun l => ?_
  have h := pairing_le r f i j k l x
  simp [pairing, Separate] at h ⊢
  linarith only [h]

lemma signedEnergy_center (r : ℕ) (f : Finset V → ℝ) (x : V) (a : V → ℝ) :
    signedEnergy r f (center x a) =
      (∑ i, ∑ j, a i * a j * moveEnergy r f i j) -
        2 * (∑ i, a i) * (∑ i, a i * moveEnergy r f x i) := by
  simp only [signedEnergy, weight_center, ← weight_sub, moveEnergy_self, sub_zero]
  have h₁ : weight a (fun i => weight a fun j => moveEnergy r f i j) =
      ∑ i, ∑ j, a i * a j * moveEnergy r f i j := by
    simp only [weight, mul_sum, mul_assoc]
  have h₂ (z : ℝ) : weight a (fun _ => z) = (∑ i, a i) * z := by rw [weight, sum_mul]
  simp only [moveEnergy_symm r f _ x, weight_sub, h₁, h₂, weight_mul_left]
  unfold weight
  ring

lemma signedEnergy_nonpos (r : ℕ) (f : Finset V → ℝ) (x : V) (a : V → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hx : a x = 0) (hd : 0 < ∑ i, a i) :
    signedEnergy r f (center x a) ≤ 0 := by
  have hp : 0 < ∑ i, center x a i ^ 2 := by
    apply sum_pos' (fun _ _ => sq_nonneg _)
    exact ⟨x, mem_univ _, sq_pos_of_ne_zero (by simp [center, hx, hd.ne'])⟩
  have h : 0 ≤ quad (center x a) (cross r f) := quad_cross_nonneg r f _
  rw [quad_identity r f (center_sum x a)] at h
  have hq := quad_center r f x a ha
  exact nonpos_of_mul_nonpos_right ((sub_nonneg.mp h).trans hq) (by positivity)

end Pendant.Octopus

namespace Pendant

/-- Weighted octopus inequality on each layer of the exclusion process. See `lem:octopus`. -/
theorem octopus {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (x : V)
    (a : V → ℝ) (f : Finset V → ℝ) (ha : ∀ i, 0 ≤ a i) (hx : a x = 0)
    (hd : 0 < ∑ i, a i) :
    (∑ i, ∑ j, a i * a j * moveEnergy r f i j) ≤
      2 * (∑ i, a i) * (∑ i, a i * moveEnergy r f x i) := by
  have h := Octopus.signedEnergy_nonpos r f x a ha hx hd
  rw [Octopus.signedEnergy_center] at h
  exact sub_nonpos.mp h

end Pendant
