module

public import MayerRatios.StrictLoss
public import MayerRatios.Activity

@[expose] public section

namespace MayerRatios.Strict

open Finset Filter Topology
open scoped Classical
noncomputable section

variable {u L : ℕ → ℝ} {h x : ℝ}

lemma uniform_bound (h₀ : u 0 = 1) (h₁ : u 1 = 1) (hu : ∀ j, 0 ≤ u j)
    (hr : LogRates u L) (hl : ∀ j, 0 ≤ L j ∧ L j ≤ (j+1:ℝ)*u j)
    (hh : h = saving u L) (hs : 0 < h) (hc : h ≤ 1/5) (n : ℕ) :
    sectionSum u (Real.exp (h-1)) n ≤ Real.exp (1-h) := by
  let t := Real.exp (h-1)
  have ht : 0 < t := Real.exp_pos _
  have hlow : (Real.exp 1)⁻¹ ≤ t := by
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hi : t * Real.exp (1-h) = 1 := by
    rw [show t = Real.exp (h-1) from rfl,← Real.exp_add,show h-1+(1-h)=0 by ring,Real.exp_zero]
  have hb (k : ℕ) : logPrefix L k t ≤ 1-h := by
    induction k with
    | zero =>
      simp only [logPrefix,range_zero,sum_empty]
      linarith
    | succ k ih =>
      by_cases hk : k < 2
      · exact (short_prefix h₀ h₁ (fun j => (hl j).2) ht.le (small_point hc) hk).trans
          (by linarith)
      have hp := (partial_bound hr h₀ hu (fun j => (hl j).1) ht.le k).trans
        (Real.exp_le_exp.mpr ih)
      have hprod := (mul_le_mul_of_nonneg_left hp ht.le).trans_eq hi
      have hs' := saving_le (fun j => (hl j).2) hlow (le_of_not_gt hk)
      rw [← difference,← hh] at hs'
      linarith
  exact (partial_bound hr h₀ hu (fun j => (hl j).1) ht.le n).trans
    (Real.exp_le_exp.mpr (hb n))

/-- Repeating a fixed block eliminates the constant in the uniform partial sum estimate. -/
lemma term_bound (h₀ : u 0 = 1) (hu : ∀ j, 0 ≤ u j)
    (join : ∀ i j, u i * u j ≤ u (i+j)) (hx : 0 ≤ x) {C : ℝ}
    (hb : ∀ n, sectionSum u x n ≤ C) (n : ℕ) : u n * x^n ≤ 1 := by
  have h (k : ℕ) : (u n * x^n)^k ≤ u (k*n) * x^(k*n) := by
    induction k with
    | zero => simp [h₀]
    | succ k ih =>
      rw [pow_succ,Nat.succ_mul,pow_add]
      refine (mul_le_mul_of_nonneg_right ih (mul_nonneg (hu _) (pow_nonneg hx _))).trans ?_
      rw [mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_right (join _ _) (by positivity)
  by_contra! hn
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C hn
  have ht : u (k*n) * x^(k*n) ≤ sectionSum u x (k*n) :=
    single_le_sum (f := fun j => u j * x^j) (fun j _ => mul_nonneg (hu j) (pow_nonneg hx _))
      (mem_range.mpr (Nat.lt_succ_self _))
  exact hk.not_ge ((h k).trans (ht.trans (hb _)))

lemma growth_cap {d : ℕ} {f : Space d → ℝ} (hu : ∀ j, 0 < rooted f j)
    (ht : ∀ n, rooted f n * Real.exp (h-1)^n ≤ 1) :
    growth f ≤ Real.exp (1-h) := by
  rw [growth,Real.exp_le_exp]
  apply csSup_le
  · exact ⟨_,1,zero_lt_one,rfl⟩
  rintro _ ⟨n,hn,rfl⟩
  have hj : (0:ℝ) < n := by exact_mod_cast hn
  have hp := Real.log_le_log (mul_pos (hu n) (pow_pos (Real.exp_pos _) n)) (ht n)
  rw [Real.log_mul (hu n).ne' (pow_pos (Real.exp_pos _) n).ne',Real.log_pow,Real.log_exp,
    Real.log_one] at hp
  rw [div_le_iff₀ hj]
  linarith only [hp]

/-- Quantitative strictness of the tree upper bound, including triangle-free supports. -/
theorem strictGrowth
    (hLoss : ∀ {d : ℕ} {f : Space d → ℝ}, Repulsive f →
      ∃ L : ℕ → ℝ, LogRates (rooted f) L ∧
      (∀ n, 0 ≤ L n ∧ L n ≤ (n+1:ℝ)*rooted f n) ∧ L 2 < 3*rooted f 2)
    {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let u := rooted f
    let h := (3/2-u 2) / Real.exp 1^2 + (2*u 2-u 3-1/3) / Real.exp 1^3
    0 < h ∧ growth f ≤ Real.exp (1-h) ∧ growth f < Real.exp 1 := by
  obtain ⟨L,hr,hl,hs⟩ := hLoss hf
  obtain ⟨h₀,h₁,h₂⟩ := initialGrowth hd hf
  have h₂' : rooted f 2 ≤ 3/2 := by
    rw [Tree.rooted_two hf]
    linarith only [((Tree.rootStar (Fin 2)).integral_range hf).2]
  obtain ⟨hp,hc⟩ := saving_bounds h₁ h₂ h₂' hr h₀ hl hs
  have hu (j : ℕ) : 0 < rooted f j := zero_lt_one.trans_le ((growthBounds hd hf).2.2.1 j).1
  have hb := uniform_bound h₀ h₁ (fun j => (hu j).le) hr hl rfl hp hc
  have ht := term_bound h₀ (fun j => (hu j).le) (treeBounds hf).1 (Real.exp_pos _).le hb
  have hg := growth_cap hu ht
  dsimp only
  rw [← saving_formula hr h₀ h₁]
  exact ⟨hp,hg,hg.trans_lt (Real.exp_lt_exp.mpr (sub_lt_self _ hp))⟩

end
end MayerRatios.Strict
