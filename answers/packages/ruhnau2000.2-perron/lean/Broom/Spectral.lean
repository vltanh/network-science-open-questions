module

public import Broom.PathCosts
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
open Finset
noncomputable section

namespace Broom

open Filter

private lemma pathOrder {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (j : ℕ) :
    pathRatio y j ≤ pathRatio x j ∧ pathMass y j ≤ pathMass x j ∧
    pathDeep y j ≤ pathDeep x j := by
  induction j with
  | zero => simp [pathRatio, pathMass, pathDeep]
  | succ j ih =>
    have a : pathRatio y (j+1) ≤ pathRatio x (j+1) := by
      rw [pathRatio, pathRatio]
      exact one_div_le_one_div_of_le (ratioDenom hx j) (by linarith [ih.1])
    have b : pathDeep y (j+1) ≤ pathDeep x (j+1) := by
      rw [deepSucc, deepSucc]
      exact mul_le_mul a ih.2.1 (massNonneg (hx.trans hxy) j) (ratioBounds hx _).1
    exact ⟨a, by unfold pathDeep at b; linarith, b⟩

/-- Each finite mass is nonincreasing in the spectral parameter. See `lem:derivative`. -/
theorem pathAntitone (j : ℕ) :
    AntitoneOn (fun x => pathRatio x j) (Set.Ici 2) ∧
    AntitoneOn (fun x => pathMass x j) (Set.Ici 2) ∧
    AntitoneOn (fun x => pathDeep x j) (Set.Ici 2) := by
  exact ⟨fun _ hx _ _ hxy => (pathOrder hx hxy j).1,
    fun _ hx _ _ hxy => (pathOrder hx hxy j).2.1,
    fun _ hx _ _ hxy => (pathOrder hx hxy j).2.2⟩

lemma pathDifferentiable {x : ℝ} (hx : 2 ≤ x) (j : ℕ) :
    DifferentiableAt ℝ (fun y => pathRatio y j) x ∧
      DifferentiableAt ℝ (fun y => pathMass y j) x := by
  induction j with
  | zero => exact ⟨differentiableAt_const 0, differentiableAt_const 0⟩
  | succ j ih =>
    have dr : DifferentiableAt ℝ (fun y => pathRatio y (j+1)) x :=
      (differentiableAt_const (1 : ℝ)).div (differentiableAt_id.sub ih.1)
        (ratioDenom hx j).ne'
    exact ⟨dr, dr.mul ((differentiableAt_const 1).add ih.2)⟩

lemma costDifferentiable {x : ℝ} (hx : 2 ≤ x) (j : ℕ) :
    DifferentiableAt ℝ (pathCost j) x := by
  obtain ⟨dr, dh⟩ := pathDifferentiable hx j
  exact ((differentiableAt_const (1 : ℝ)).add differentiableAt_id).add (dh.sub dr)

/-- Pointwise convergence of the path weights at every spectral parameter above two.
See `lem:convergence`. -/
theorem pathLimit (q : ℝ) (hq : 0 < q) (hu : q < 1) :
    Filter.Tendsto (pathRatio (q+1/q)) Filter.atTop (nhds q) ∧
    Filter.Tendsto (pathDeep (q+1/q)) Filter.atTop (nhds (q^2/(1-q))) := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hu
  have p : Tendsto (fun j : ℕ => q^(2*j)) atTop (nhds 0) := by
    simpa only [Nat.mul_comm 2, pow_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using t.pow 2
  have r : Tendsto (pathRatio (q+1/q)) atTop (nhds q) := by
    have h := ((tendsto_const_nhds (x := 1) |>.sub p).const_mul q).div
      ((tendsto_const_nhds (x := 1)).sub (p.mul_const (q^2))) (by norm_num)
    rw [show pathRatio (q+1/q) = (fun j => q*(1-q^(2*j))/(1-q^(2*j+2))) from
      funext (fun i => (pathClosed q hq hu i).1)]
    simpa only [pow_add, zero_mul, sub_zero, mul_one, div_one] using! h
  have h : Tendsto (pathMass (q+1/q)) atTop (nhds (q/(1-q))) := by
    have d : 0 < 1-q := sub_pos.mpr hu
    have t' := ((tendsto_const_nhds (x := 1) |>.sub t).const_mul q).div
      (((tendsto_const_nhds (x := 1)).add (t.mul_const q)).const_mul (1-q))
      (by simpa using d.ne')
    rw [show pathMass (q+1/q) = (fun j => q*(1-q^j)/((1-q)*(1+q^(j+1)))) from
      funext (fun i => (pathClosed q hq hu i).2)]
    simpa only [pow_succ, zero_mul, add_zero, sub_zero, mul_one] using! t'
  refine ⟨r, ?_⟩
  have d : 0 < 1-q := sub_pos.mpr hu
  rw [show q^2/(1-q) = q/(1-q)-q by field_simp; ring]
  exact h.sub r

lemma rootOrder {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (j : ℕ) :
    5/y + pathRatio y j ≤ 5/x + pathRatio x j := by
  apply add_le_add _ (pathOrder hx hxy j).1
  have h := one_div_le_one_div_of_le (show 0 < x by linarith) hxy
  rw [div_eq_mul_one_div, div_eq_mul_one_div (5 : ℝ)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- The degree-six secular equation has a unique root in the indicated interval. See `lem:six`. -/
theorem degreeSixRoot (j : ℕ) (hj : 2 ≤ j) :
    ∃ μ : ℝ, 62/25 < μ ∧ μ < 5/2 ∧ μ = 5/μ + pathRatio μ j ∧
      ∀ x : ℝ, 2 ≤ x → x = 5/x + pathRatio x j → x = μ := by
  let f := fun x => x - (5/x + pathRatio x j)
  have inc : StrictMonoOn f (Set.Ici 2) := by
    intro x hx y _ hxy
    dsimp [f]
    linarith [rootOrder hx hxy.le j]
  have cont : ContinuousOn f (Set.Icc (62/25) (5/2)) := by
    intro x hx
    have hx' : 2 ≤ x := by linarith [hx.1]
    have dr := (pathDifferentiable hx' j).1
    have q : DifferentiableAt ℝ (fun y => 5/y) x :=
      (differentiableAt_const (5 : ℝ)).div differentiableAt_id (by
        change x ≠ 0
        linarith)
    exact (differentiableAt_id.sub (q.add dr)).continuousAt.continuousWithinAt
  have lo : f (62/25) < 0 := by
    have h := (ratioStrict (show (2 : ℝ) ≤ 62/25 by norm_num)).monotone hj
    have z : pathRatio (62/25) 2 = 1550/3219 := by norm_num [pathRatio]
    dsimp [f]
    linarith
  have hi : 0 < f (5/2) := by
    have h := ratioBelowRay (show (0 : ℝ) < 1/2 by norm_num) (by norm_num) j
    rw [show (1/2 : ℝ) + 1/(1/2) = 5/2 by norm_num] at h
    dsimp [f]
    linarith
  obtain ⟨μ, hμ, h⟩ := intermediate_value_Ioo (by norm_num : (62/25 : ℝ) ≤ 5/2)
    cont (show (0 : ℝ) ∈ Set.Ioo (f (62/25)) (f (5/2)) from ⟨lo, hi⟩)
  refine ⟨μ, hμ.1, hμ.2, sub_eq_zero.mp h, ?_⟩
  intro x hx he
  exact inc.injOn hx (show 2 ≤ μ by linarith [hμ.1]) ((sub_eq_zero.mpr he).trans h.symm)

lemma rootBounds {j : ℕ} (hj : 2 ≤ j) {μ : ℝ} (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ j) : 62/25 < μ ∧ μ < 5/2 := by
  obtain ⟨y, h, k, _, e⟩ := degreeSixRoot j hj
  rw [e μ hm he]
  exact ⟨h, k⟩

end Broom
