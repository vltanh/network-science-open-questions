module

public import MayerRatios.QuantGrowth
public import MayerRatios.QuantWindow

/-! Dimension-independent quantitative ratio control at the activity radius. -/

@[expose] public section

namespace MayerRatios.Quant

open Filter Topology Finset
open scoped BigOperators Classical

noncomputable section


private theorem squareMajorant {n : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ Real.log (n+1:ℝ)) :
    (1 + Real.log n / Real.log (3/2)) * (6 * Real.log (n+1:ℝ) + 5) ≤
    (11 * (1 + 1 / Real.log (3/2))) * Real.log (n+1:ℝ)^2 := by
  have hc : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have hr : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := Real.log_le_log hr (by simp : (n:ℝ) ≤ n+1)
  have h₁ : 1 + Real.log n / Real.log (3/2) ≤
      (1 + 1 / Real.log (3/2)) * Real.log (n+1:ℝ) := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    exact add_le_add hL (div_le_div_of_nonneg_right h hc.le)
  refine (mul_le_mul h₁ (show 6 * Real.log (n+1:ℝ) + 5 ≤
    11 * Real.log (n+1:ℝ) by linarith) (by positivity) (by positivity)).trans (le_of_eq ?_)
  ring

private theorem halfCurvature {u : ℕ → ℝ} {g A : ℝ} {j : ℕ}
    (pos : ∀ i, 0 < u i)
    (h : u (j+1)^2 ≤ Real.exp (A / (j+1:ℝ)) * u j * u (j+2)) :
    let v := fun k : ℕ => k * Real.log g - Real.log (u k)
    v (j+2) - v (j+1) ≤ v (j+1) - v j + A / (j+1:ℝ) := by
  have hl := Real.log_le_log (pow_pos (pos (j+1)) 2) h
  rw [Real.log_pow, Real.log_mul (mul_pos (Real.exp_pos _) (pos j)).ne' (pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (pos j).ne', Real.log_exp] at hl
  dsimp
  push_cast at hl ⊢
  linarith

private theorem ratioIdentity {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    (pos : ∀ k, 0 < rooted f k) (n : ℕ) :
    let v := fun k : ℕ => k * Real.log (growth f) - Real.log (rooted f k)
    (-(radius f)) * (mayer f (n+2) / mayer f (n+1)) =
      Real.exp (v n - v (n+1)) * ((n+1:ℝ) / (n+2:ℝ)) := by
  have hg : 0 < growth f := Real.exp_pos _
  have hm : 0 < mass f := hf.pos
  have he : 0 < rooted f n := pos n
  have hr : (-mass f)^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hm.ne')
  intro v
  have hdiff : v n - v (n+1) =
      Real.log (rooted f (n+1)) - Real.log (rooted f n) - Real.log (growth f) := by
    unfold v
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [hdiff, Real.exp_sub, Real.exp_sub, Real.exp_log (pos _), Real.exp_log he, Real.exp_log hg]
  rw [radius, show n+2 = n+1+1 by rfl, mayer, mayer, pow_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem transferRatio {x K : ℝ} {n : ℕ} (hK : 0 < K)
    (hL : 1 ≤ Real.log (n+1:ℝ))
    (hx : |x| ≤ K * (Real.log (n+1:ℝ) / Real.sqrt (n+1:ℝ)))
    (hsmall : K * (Real.log (n+1:ℝ) / Real.sqrt (n+1:ℝ)) ≤ 1) :
    |Real.exp x * ((n+1:ℝ)/(n+2:ℝ)) - 1| ≤
      (2*K+1) * Real.log (n+2:ℝ) / Real.sqrt (n+1:ℝ) := by
  have hq : (n+1:ℝ)/(n+2:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have he := Real.abs_exp_sub_one_le (hx.trans hsmall)
  have h₀ : 1/(n+2:ℝ) ≤ Real.log (n+1:ℝ) / Real.sqrt (n+1:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hs : Real.sqrt (n+1:ℝ) ≤ (n+1:ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr (by simp))
    exact (hs.trans (by linarith : (n+1:ℝ) ≤ n+2)).trans
      (le_mul_of_one_le_left (by positivity) hL)
  have h₁ : |(Real.exp x - 1) * ((n+1:ℝ) / (n+2:ℝ))| ≤ 2 * |x| := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (n+1:ℝ)/(n+2:ℝ) by positivity)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hq).trans he
  have h₂ : Real.log (n+1:ℝ) ≤ Real.log (n+2:ℝ) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [show Real.exp x * ((n+1:ℝ)/(n+2:ℝ)) - 1 =
      (Real.exp x - 1) * ((n+1:ℝ)/(n+2:ℝ)) - 1/(n+2:ℝ) by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ 1/(n+2:ℝ) by positivity)]
  refine (add_le_add h₁ h₀).trans ?_
  refine le_trans (b := (2*K+1) * Real.log (n+1:ℝ) / Real.sqrt (n+1:ℝ)) ?_
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity))
  rw [mul_div_assoc]
  linarith

/-- A common rate for the signed pressure ratio, including the factorial shift. -/
theorem universalRatio
    (hInitial : ∀ {d : ℕ}, 0 < d → ∀ {f : Space d → ℝ}, Repulsive f →
      rooted f 0 = 1 ∧ rooted f 1 = 1 ∧ 9/8 ≤ rooted f 2)
    (hTrees : ∀ {d : ℕ} {f : Space d → ℝ}, Repulsive f →
      (∀ i j, rooted f i * rooted f j ≤ rooted f (i+j)) ∧
      (∀ n : ℕ, 2 ≤ n →
        rooted f n ≤ ∑ i ∈ splitSizes n, ((n:ℝ)-i+1) * rooted f i * rooted f (n-i)))
    (hCurvature : ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      (rooted f (n+1))^2 ≤ Real.exp (A / (n+1:ℝ)) * rooted f n * rooted f (n+2))
    (hCap : ∀ {d : ℕ} {f : Space d → ℝ}, Repulsive f → ∀ n : ℕ,
      rooted f n ≤ Real.exp (n+1:ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      |-(radius f) * (mayer f (n+2) / mayer f (n+1)) - 1| ≤
        K * Real.log (n+2:ℝ) / Real.sqrt (n+1:ℝ) := by
  obtain ⟨A, hA, N, hc⟩ := hCurvature
  let C := 11 * (1 + 1 / Real.log (3/2))
  let K := C + 8*A
  have hK : 0 < K := by
    have := Real.log_pos (show (1:ℝ) < 3/2 by norm_num)
    unfold K C
    positivity
  have hbig : Tendsto (fun n : ℕ => Real.log (n+1:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun n : ℕ => K * (Real.log (n+1:ℝ) / Real.sqrt (n+1:ℝ))) atTop
      (𝓝 0) := by simpa using logScale.const_mul K
  refine ⟨2*K+1, by positivity, ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((((eventually_ge_atTop (2*N+1)).and (hbig.eventually (eventually_ge_atTop 1))).and
      (logScale.eventually_le_const (by norm_num : (0:ℝ) < 1/8))).and
      (hs.eventually_le_const zero_lt_one))
  refine ⟨M, ?_⟩
  intro d hd f hf n hn
  obtain ⟨⟨⟨hnN, hL⟩, hsmall⟩, htiny⟩ := hM n hn
  obtain ⟨_, _, hbound, _, hdef⟩ := growthBounds hInitial hTrees ⟨A,hA,N,hc⟩ hCap hd hf
  have pos (j : ℕ) : 0 < rooted f j := zero_lt_one.trans_le (hbound j).1
  let v := fun j : ℕ => j * Real.log (growth f) - Real.log (rooted f j)
  have hv (j : ℕ) : 0 ≤ v j := by
    have h := Real.log_le_log (pos j) (hbound j).2
    rw [Real.log_pow] at h
    exact sub_nonneg.mpr h
  have hn₁ : 1 ≤ n := by omega
  have hstep := chooseWindow (u := v) hn₁ (show 2*N ≤ n by omega) hA
    (Real.one_le_sqrt.mpr (by simp : (1:ℝ) ≤ n+1)) (Real.sq_sqrt (by positivity))
    hL hsmall hv ((hdef n hn₁).trans (squareMajorant hn₁ hL))
    (fun j hj => halfCurvature (g := growth f) pos (hc d hd f hf j hj))
  rw [ratioIdentity hf pos n]
  exact transferRatio hK hL ((abs_sub_comm _ _).le.trans hstep) htiny

end

end MayerRatios.Quant
