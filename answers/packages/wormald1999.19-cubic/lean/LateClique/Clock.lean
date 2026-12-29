module

public import LateClique.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type}

open Real

/-- Bound the holding time mean at a state with at least four active vertices. See `lem:eligible`. -/
theorem eligible (i a f : ℝ) (hi : 0 < i) (ha : 4 ≤ a) (hd : 2*i ≤ 3*a)
    (hf : a*(a-3)/2 ≤ f) : 1/f ≤ 18/i^2 := by
  have ha0 : 0 < a := by linarith
  have h₁ : a^2 ≤ 8 * f := by nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr ha)]
  have h₂ : i^2 ≤ 18 * f := by nlinarith [pow_le_pow_left₀ (by positivity) hd 2]
  have hf0 : 0 < f := by nlinarith [sq_pos_of_pos hi]
  rw [div_le_div_iff₀ hf0 (by positivity)]
  linarith

private theorem compare (f f' p p' : ℝ → ℝ) (h0 : f 0 ≤ p 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hp : ∀ t, HasDerivAt p (p' t) t)
    (hh : ∀ t, 0 ≤ t → exp t * (f' t + f t) ≤ p' t)
    (z : ℝ) (hz : 0 ≤ z) : exp z * f z ≤ p z := by
  let g : ℝ → ℝ := fun t => exp t * f t - p t
  have hg (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt g (exp t * f t + exp t * f' t - p' t) t :=
    ((hasDerivAt_exp t).mul (hd t ht)).sub (hp t)
  have hmono : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      rw [(hg t ht').deriv]
      linarith [hh t ht']
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  simp only [g, exp_zero, one_mul] at h
  linarith

/-- Compare the killed degree distribution with a Poisson lower tail. See `lem:hazard`. -/
theorem hazard (a b c a' b' c' : ℝ → ℝ)
    (hi : a 0 ≤ 1 ∧ b 0 ≤ 1 ∧ c 0 ≤ 1)
    (ha : ∀ t, 0 ≤ t → HasDerivAt a (a' t) t ∧ a' t ≤ -a t)
    (hb : ∀ t, 0 ≤ t → HasDerivAt b (b' t) t ∧ b' t ≤ a t - b t)
    (hc : ∀ t, 0 ≤ t → HasDerivAt c (c' t) t ∧ c' t ≤ b t - c t)
    (z : ℝ) (hz : 0 ≤ z) : c z ≤ miss z := by
  have h₁ (t : ℝ) (ht : 0 ≤ t) : exp t * a t ≤ 1 := by
    refine compare a a' (fun _ => 1) (fun _ => 0) hi.1 (fun s hs => (ha s hs).1)
      (fun s => hasDerivAt_const s 1) ?_ t ht
    intro s hs
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos s).le (by linarith [(ha s hs).2])
  have h₂ (t : ℝ) (ht : 0 ≤ t) : exp t * b t ≤ 1+t := by
    refine compare b b' (fun s => 1+s) (fun _ => 1) (by simpa using hi.2.1)
      (fun s hs => (hb s hs).1) (fun s => (hasDerivAt_id' s).const_add 1) ?_ t ht
    intro s hs
    exact (mul_le_mul_of_nonneg_left (by linarith [(hb s hs).2] : b' s + b s ≤ a s)
      (exp_pos s).le).trans (h₁ s hs)
  rw [miss, le_div_iff₀ (exp_pos _), mul_comm]
  refine compare c c' (fun s => 1+s+s^2/2) (fun s => 1+s) (by simpa using hi.2.2)
    (fun s hs => (hc s hs).1) ?_ ?_ z hz
  · intro s
    convert ((hasDerivAt_id' s).const_add (1:ℝ)).add
      (((hasDerivAt_id' s).pow 2).div_const 2) using 1
    norm_num
  · intro s hs
    exact (mul_le_mul_of_nonneg_left (by linarith [(hc s hs).2] : c' s + c s ≤ b s)
      (exp_pos s).le).trans (h₂ s hs)

end LateClique
