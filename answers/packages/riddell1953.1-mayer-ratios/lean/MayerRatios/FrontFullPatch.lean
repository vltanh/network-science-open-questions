module

public import MayerRatios.FrontFullBulk
public import MayerRatios.FrontFullSchwarz

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

namespace Full

variable {d : ℕ} {f : Space d → ℝ} {A : Set (Space d)} {h r s t : ℝ}

/-- Fix the missing volume in advance. One bulk coefficient excludes a zero-free disk
for every patch at the selected scale. -/
lemma patch_zero (hd : 0 < d) (hf : Repulsive f) (hs : radius f < s) (hh : 0 < h) :
    ∃ L : ℝ, 0 < L ∧ ∀ A : Set (Space d), MeasurableSet A → ∀ x ∈ centres A L h,
      ∃ z ∈ ball (0:ℂ) s, gasSum f (A ∩ closedBall x L) z = 0 := by
  obtain ⟨r,hr,hr'⟩ := exists_between hs
  obtain ⟨L,hL,k,hk⟩ := witness hd hf hr hh (2*s*r/(s-r))
  refine ⟨L,hL,fun A ha x hx => ?_⟩
  obtain ⟨hv,hb⟩ := hk A ha x hx
  by_contra! hz
  exact hb.not_ge (zero_free_cap hd hf (ha.inter measurableSet_closedBall) hv
    ((activityLaw hd hf).1.trans hr) hr' hz k)

lemma log_schwarz {H V : ℝ} {N : ℕ} (hs : 0 < s) (ht : s < t) (hv : 0 ≤ V)
    (hh : 0 ≤ H) (he : 1 ≤ (Real.exp (V*t+H) + 1) * (s/t)^(N+1)) :
    (N+1:ℝ) * Real.log (t/s) - V*t - Real.log 2 ≤ H := by
  have hp := hs.trans ht
  have hm : 1 ≤ Real.exp (V*t+H) := Real.one_le_exp_iff.mpr (by positivity)
  have hi : 1 ≤ (2 * Real.exp (V*t+H)) * (s/t)^(N+1) :=
    he.trans (mul_le_mul_of_nonneg_right (by rw [two_mul]; exact add_le_add le_rfl hm)
      (by positivity))
  have hlog := Real.log_nonneg hi
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_pow,Real.log_div hs.ne' hp.ne',Nat.cast_add,Nat.cast_one] at hlog
  rw [Real.log_div hp.ne' hs.ne']
  linarith only [hlog]

/-- A uniform linear lower bound for all Taylor sections on the selected patches. -/
lemma patch_growth (hd : 0 < d) (hf : Repulsive f) (hs : radius f < s)
    (ht : s < t) (hh : 0 < h) :
    ∃ L : ℝ, 0 < L ∧ ∀ N : ℕ, ∀ A : Set (Space d), MeasurableSet A → ∀ x ∈ centres A L h,
      (N+1:ℝ)*Real.log (t/s) - (2*L)^d*t - Real.log 2 ≤
        headSum f (A ∩ closedBall x L) t N := by
  obtain ⟨L,hL,hz⟩ := patch_zero hd hf hs hh
  have hp := (activityLaw hd hf).1.trans hs
  have hpt := hp.trans ht
  refine ⟨L,hL,fun N A hA x hx => ?_⟩
  obtain ⟨z,hu,he⟩ := hz A hA x hx
  have hn : 0 ≤ headSum f (A ∩ closedBall x L) t N :=
    sum_nonneg (fun _ _ => by positivity)
  refine log_schwarz hp ht (by positivity) hn ?_
  exact schwarz hd hf (hA.inter measurableSet_closedBall) (patch_finite _ _ _)
    (patch_volume hL.le hA hx).2 le_rfl ht hu he

lemma growing (hd : 0 < d) (hf : Repulsive f) (ht : radius f < t) (hh : 0 < h) :
    ∃ L : ℝ, 0 < L ∧ ∀ H : ℝ, ∃ N : ℕ, ∀ A : Set (Space d),
      MeasurableSet A → ∀ x ∈ centres A L h,
        H ≤ headSum f (A ∩ closedBall x L) t N := by
  obtain ⟨s,hs,hs'⟩ := exists_between ht
  obtain ⟨L,hL,hg⟩ := patch_growth hd hf hs hs' hh
  have hp := (activityLaw hd hf).1.trans hs
  have hm := Real.log_pos ((one_lt_div hp).mpr hs')
  refine ⟨L,hL,fun H => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_ge ((H + (2*L)^d*t + Real.log 2) / Real.log (t/s))
  rw [div_le_iff₀ hm] at hN
  refine ⟨N,fun A hA x hx => le_trans ?_ (hg N A hA x hx)⟩
  linarith only [hN,hm]

end Full

/-- Beyond the radius, the positive Taylor sections grow uniformly for the allowed patches. -/
theorem largePatch {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {t : ℝ} (ht : radius f < t) :
    ∃ L h : ℝ, 0 < L ∧ 0 < h ∧ ∀ H : ℝ, ∃ N : ℕ, ∀ A : Set (Space d),
      MeasurableSet A → ∀ x ∈ centres A L h,
        H ≤ headSum f (A ∩ Metric.closedBall x L) t N := by
  obtain ⟨L,hL,hg⟩ := Full.growing hd hf ht zero_lt_one
  exact ⟨L,1,hL,zero_lt_one,hg⟩

end
end MayerRatios.Front
