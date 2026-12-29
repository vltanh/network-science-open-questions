module

public import LastCycles.Interpolation

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

open Filter Topology

variable {n d l r : ℕ} {K X Y : ℝ}

def jointMoment (d l r n : ℕ) :=
  run d (fun G : Graph (Fin n) => cycles l G ^ r * indicator (regular d) G)
    (d*n/2) emptyGraph

lemma joint_le (d l r n : ℕ) :
    jointMoment d l r n ≤ finalMoment d l r n := by
  apply run_mono
  intro G
  apply mul_le_of_le_one_right (pow_nonneg (cycles_nonneg _ _) _)
  unfold indicator
  split <;> norm_num

lemma trunc_high (hK : 0 < K) (hX : 0 ≤ X) (r : ℕ) :
    X^r ≤ K^r + K⁻¹ * X^(r+1) := by
  rcases le_total X K with h|h
  · exact (pow_le_pow_left₀ hX h r).trans (le_add_of_nonneg_right (by positivity))
  have hh := mul_le_mul_of_nonneg_left h (pow_nonneg hX r)
  rw [pow_succ]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [← div_eq_inv_mul,le_div_iff₀ hK]
  exact hh

lemma joint_lower (hK : 0 < K) (d l r n : ℕ) :
    finalMoment d l r n - jointMoment d l r n ≤
      K^r * (1-finish n d) + K⁻¹ * finalMoment d l (r+1) n := by
  have hh (G : Graph (Fin n)) :
      cycles l G ^ r ≤
        cycles l G ^ r * indicator (regular d) G +
        (K^r * (1 + (-1)*indicator (regular d) G) + K⁻¹ * cycles l G ^ (r+1)) := by
    unfold indicator
    split
    · have := cycles_nonneg l G
      simp
      positivity
    simpa using trunc_high hK (cycles_nonneg l G) r
  have hm := run_mono hh d (d*n/2) emptyGraph
  simp only [run_plus,run_scale,run_const] at hm
  simp only [jointMoment,finalMoment,finish,process,Fintype.card_fin]
  linarith

lemma centered_joint (d l r : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    Tendsto (fun n => jointMoment d l r n - finalMoment d l r n * finish n d)
      (evenOrders d) (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := boundedMoments d l r hd hl
  obtain ⟨B,hB,hb'⟩ := boundedMoments d l (r+1) hd hl
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := B / (ε/3)
  have hK : 0 < K := by unfold K; positivity
  have hk : K⁻¹*B = ε/3 := by unfold K; field_simp
  have hh := ((finishLaw d hd).const_sub 1).const_mul (C+K^r)
  rw [sub_self,mul_zero] at hh
  filter_upwards [hh.eventually (ge_mem_nhds (show 0 < ε/3 by positivity))] with n hn
  have h₁ : 0 ≤ 1 - finish n d := sub_nonneg.mpr (prob_bounds _ _ _ _).2
  have h₂ := mul_le_mul_of_nonneg_right (hb n) h₁
  have h₃ : 0 ≤ finalMoment d l r n :=
    (early_nonneg _ _ _ _ 0).trans (early_le _ _ _ _ _)
  have h₄ := (joint_lower hK d l r n).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb' n) (inv_nonneg.mpr hK.le)))
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨by linarith [mul_nonneg h₃ h₁,mul_nonneg hC.le h₁],
    by linarith [joint_le d l r n,mul_nonneg (pow_nonneg hK.le r) h₁]⟩

/-- Asymptotic equivalence in absolute error of conditional and unconditional moments. See `cor:condition`. -/
theorem conditionedMoments (d l r : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    Filter.Tendsto (fun n => regularMoment d l r n - finalMoment d l r n)
      (evenOrders d) (nhds 0) := by
  have h := (centered_joint d l r hd hl).div (finishLaw d hd) one_ne_zero
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [(finishLaw d hd).eventually (lt_mem_nhds zero_lt_one)] with n hn
  show (_ - _) / finish n d = jointMoment d l r n / finish n d - finalMoment d l r n
  rw [sub_div,mul_div_cancel_right₀ _ hn.ne']

end LastCycles
