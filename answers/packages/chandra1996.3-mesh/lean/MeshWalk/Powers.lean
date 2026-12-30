module

public import MeshWalk.Spectral

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace MeshWalk


private lemma cross {I : Type} [Fintype I] (u v x y : I → ℝ) (r : ℝ) :
    pair (r • u + v) (r • x + y) =
      r^2 * pair u x + r * pair u y + r * pair v x + pair v y ∧
    pair (r • u - v) (r • x - y) =
      r^2 * pair u x - r * pair u y - r * pair v x + pair v y := by
  unfold pair
  constructor
  · simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Turn a two-sided form estimate into a square-norm estimate. See `lem:operator`. -/
theorem operatorStep {I : Type} [Fintype I]
    (Q : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (ρ : ℝ)
    (hρ : 0 < ρ) (hs : ∀ f g, pair f (Q g) = pair g (Q f))
    (hq : bounded Q ρ) (f : I → ℝ) :
    pair (Q f) (Q f) ≤ ρ^2 * pair f f := by
  have hp := (hq (ρ • f + Q f)).2
  have hm := (hq (ρ • f - Q f)).1
  rw [map_add, map_smul, (cross _ _ _ _ _).1, (cross _ _ _ _ _).1] at hp
  rw [map_sub, map_smul, (cross _ _ _ _ _).2, (cross _ _ _ _ _).2] at hm
  rw [hs f (Q f)] at hp hm
  apply le_of_mul_le_mul_left _ hρ
  linarith only [hp,hm]

private lemma powerNorm {I : Type} [Fintype I]
    (Q : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (ρ : ℝ)
    (hρ : 0 < ρ) (hs : ∀ f g, pair f (Q g) = pair g (Q f))
    (hq : bounded Q ρ) (f : I → ℝ) (L : ℕ) :
    pair (Q^[L] f) (Q^[L] f) ≤ (ρ^L)^2 * pair f f := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply', pow_succ ρ L]
    apply (operatorStep Q ρ hρ hs hq _).trans
    rw [mul_pow, mul_comm ((ρ^L)^2), mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)

/-- Control all product-walk moments. See `thm:powers`. -/
theorem operatorPowers {I : Type} [Fintype I]
    (Q : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (ρ : ℝ)
    (hρ : 0 < ρ) (hs : ∀ f g, pair f (Q g) = pair g (Q f))
    (hq : bounded Q ρ) (f : I → ℝ) (L : ℕ) :
    pair f (Q^[L] f) ≤ ρ^L * pair f f := by
  let g := Q^[L] f
  have hq' : 0 ≤ pair (ρ^L • f - g) (ρ^L • f - g) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  rw [(cross _ _ _ _ _).2] at hq'
  have comm : pair g f = pair f g := sum_congr rfl fun _ _ => mul_comm _ _
  rw [comm] at hq'
  apply le_of_mul_le_mul_left _ (pow_pos hρ L)
  change ρ ^ L * pair f g ≤ _
  have hnorm : pair g g ≤ (ρ^L)^2 * pair f f := powerNorm Q ρ hρ hs hq f L
  linarith only [hq',hnorm]

/-- Bound the zero set of the survival statistic by its relative variance. See `lem:survival`. -/
theorem survival {I : Type} [Fintype I] (Z : I → ℝ)
    (u : Finset I) (hu : ∀ i ∈ u, Z i = 0)
    (r b : ℝ) (hr : 0 < r) (h₁ : ∑ i, Z i = Fintype.card I * r)
    (h₂ : ∑ i, (Z i)^2 ≤ (1+b) * Fintype.card I * r^2) :
    (u.card : ℝ) ≤ b * Fintype.card I := by
  have hu' : (u.card:ℝ)*r^2 ≤ ∑ i, (Z i-r)^2 := by
    have hid : (u.card:ℝ)*r^2 = ∑ i ∈ u, (Z i-r)^2 := by
      calc
        _ = ∑ _i ∈ u, r^2 := by simp
        _ = _ := sum_congr rfl fun i hi => by simp [hu i hi]
    rw [hid]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  simp_rw [sub_sq] at hu'
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h₁, sum_const,
    card_univ, nsmul_eq_mul] at hu'
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  linarith only [hu',h₂]

end MeshWalk
