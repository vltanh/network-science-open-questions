module

public import ExcessFraction.Discrete

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ExcessFraction


/-- The tree equation gives a quadratic lower bound on the distance to its singularity. See `lem:tree`. -/
theorem tree (T : ℝ) (ht : 0 ≤ T) (hu : T ≤ 1) :
    (1-T)^2 ≤ 2*(1-T*Real.exp (1-T)) := by
  let f (x : ℝ) := 2*(1-x*Real.exp (1-x)) - (1-x)^2
  have fd (x : ℝ) : HasDerivAt f (2*(1-x)*(1-Real.exp (1-x))) x := by
    have g := (hasDerivAt_id' x).const_sub 1
    have k := ((hasDerivAt_id' x).mul g.exp).const_sub 1
    convert (k.const_mul 2).sub (g.pow 2) using 1
    norm_num
    ring
  have h : AntitoneOn f (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ => (fd x).continuousAt.continuousWithinAt)
      (fun x _ => (fd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hi := (interior_subset hx).2
    rw [(fd _).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact mul_nonneg (by norm_num) (sub_nonneg.mpr hi)
    · linarith [Real.add_one_le_exp (1-x)]
  have h₁ : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h₂ := h ⟨ht,hu⟩ h₁ hu
  rw [show f 1 = 0 by simp [f]] at h₂
  exact sub_nonneg.mp h₂

/-- The tree majorant yields the uniform inverse-depth bound. See `thm:endpoint`. -/
theorem endpoint {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : Rule ι) (b : Rule κ) (n : ℕ) (h : agree a b n)
    (T : ℝ) (ht : 0 ≤ T) (hu : T ≤ 1) (he : T*Real.exp (1-T) = shrink (n+2))
    (hb : value a 1 - shrink (n+2) * value a (shrink (n+2)) ≤ Real.exp 1*(1-T)) :
    value a 1 - value b 1 ≤ 2 * Real.sqrt 2 * Real.exp 1 / (n+2:ℝ) := by
  have g := tree T ht hu
  rw [he, shrink] at g
  push_cast at g
  let s : ℝ := n+2
  have hs : 0 < s := by unfold s; positivity
  have g' : (1-T)^2 ≤ 2/(s^2+1) := by
    convert g using 1
    change 2/(s^2+1) = 2*(1-s^2/(s^2+1))
    field_simp
    ring
  have g₂ := (le_div_iff₀ (by positivity : 0 < s^2+1)).mp g'
  have g₃ : (1-T)*s ≤ Real.sqrt 2 := by
    have : ((1-T)*s)^2 ≤ (Real.sqrt 2)^2 := by
      rw [Real.sq_sqrt (by norm_num)]
      nlinarith [sq_nonneg (1-T)]
    exact le_of_sq_le_sq this (Real.sqrt_nonneg _)
  refine (comparison a b n h).trans ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans ?_)
  rw [le_div_iff₀ hs]
  convert mul_le_mul_of_nonneg_left g₃ (by positivity : 0 ≤ 2*Real.exp 1) using 1 <;> ring

/-- A unit submass with quadratic mean gives at least factorial growth. See `thm:factorial`. -/
theorem factorial {ι : Type} [Fintype ι] (r : ℕ) (z : ℝ) (w v : ι → ℝ)
    (hz : 0 ≤ z) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, w i = 1)
    (hm : ((r:ℝ)+1)*(r+2)/4 ≤ ∑ i, w i * v i) :
    (r.factorial:ℝ) * (z/4)^r ≤
      z^r * (∑ i, w i * (v i)^r) / r.factorial := by
  have hj := (convexOn_pow (𝕜 := ℝ) r).map_sum_le (w := w) (p := v)
    (fun i _ => hw i) hs (fun i _ => hv i)
  simp only [smul_eq_mul] at hj
  have h₁ : (r:ℝ)^2/4 ≤ ∑ i, w i*v i := by
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have h₂ := (pow_le_pow_left₀ (by positivity) h₁ r).trans hj
  have hf : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  rw [le_div_iff₀ (by positivity : 0 < (r.factorial:ℝ))]
  calc
    _ = (r.factorial:ℝ)^2 * (z/4)^r := by ring
    _ ≤ ((r:ℝ)^r)^2 * (z/4)^r := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hf 2) (by positivity)
    _ = z^r * ((r:ℝ)^2/4)^r := by
      rw [← pow_mul, mul_comm r 2, pow_mul, div_pow, div_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

end ExcessFraction
