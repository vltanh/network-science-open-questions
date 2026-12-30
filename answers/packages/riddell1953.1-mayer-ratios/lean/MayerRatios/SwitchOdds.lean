module

public import MayerRatios.SwitchCrossing

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b : ℝ} {w : ℂ}

open Real

lemma sinc_gt (hy : 0 < y) (hp : y < π) : 0 < sinc y :=
  sinc_pos (by rwa [abs_of_pos hy])

lemma anyCross (hy : 0 < y) (hp : y < π) (hc : 0 < c y) : ∃ r, enters y r := by
  let a := sinc y
  have ha := sinc_gt hy hp
  let f (t : ℝ) := a*t*cos t + c y*sin t
  let l := π/2+2*π
  let u := π+2*π
  have hl : 0 < f l := by simpa [f,l,cos_add_two_pi,sin_add_two_pi] using hc
  have hu : f u < 0 := by
    unfold f u
    rw [cos_add_two_pi,sin_add_two_pi,cos_pi,sin_pi]
    dsimp [a]
    nlinarith [mul_pos ha pi_pos]
  have hlu : l ≤ u := by unfold l u; linarith [pi_pos]
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' hlu
    (show ContinuousOn f (Set.Icc l u) by unfold f; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (f u) (f l) from ⟨hu.le,hl.le⟩)
  have hlv : l < v := hv.1.lt_of_ne fun h => hl.ne (by rw [h,he])
  have hv' : π < v := (show π < l by unfold l; linarith [pi_pos]).trans hlv
  have hcos : cos v < 0 := by
    have hu' : v-2*π ≤ π := by linarith only [show v ≤ π+2*π from hv.2]
    have hl' : π/2 < v-2*π := by linarith only [show π/2+2*π < v from hlv]
    have h := strictAntiOn_cos ⟨(half_pos pi_pos).le,half_le_self pi_pos.le⟩
      ⟨(half_pos pi_pos).le.trans hl'.le,hu'⟩ hl'
    rwa [cos_pi_div_two,show cos (v-2*π) = cos v by rw [← cos_add_two_pi (v-2*π),sub_add_cancel]] at h
  refine ⟨1/(-2*cos v),hc,one_div_pos.mpr (mul_pos_of_neg_of_neg (by norm_num) hcos),
    v,hv',?_,?_⟩
  · have := hcos.ne
    field_simp
    ring
  have := hcos.ne
  unfold f a at he
  field_simp
  linear_combination he

def levels : Set ℝ := {r | ∃ y b, 0 < y ∧ y < π ∧ enters y b ∧ r = odds y b}

lemma someLevel : levels.Nonempty := by
  obtain ⟨x,hx,hx'⟩ := exists_between (half_lt_self pi_pos)
  have hy := (half_pos pi_pos).trans hx
  have hc : 0 < c x := by
    have h := strictAntiOn_cos ⟨(half_pos pi_pos).le,half_le_self pi_pos.le⟩ ⟨hy.le,hx'.le⟩ hx
    simpa [c] using h
  obtain ⟨b,hb⟩ := anyCross hy hx' hc
  exact ⟨_,x,b,hy,hx',hb,rfl⟩

lemma oddsBound (hy : 0 < y) (hp : y < π) (hc : 0 < c y) (hb : 1/2 ≤ b) :
    (1+b)/4 ≤ odds y b := by
  have h : 0 < b := by linarith
  have hu : c y ≤ 1 := neg_le.mpr (neg_one_le_cos y)
  have ha := sinc_gt hy hp
  have hd : 0 < 1+2*b*c y := by positivity
  have hl : b ≤ abscissa y b :=
    (le_div_iff₀ ha).mpr ((mul_le_of_le_one_right h.le (sinc_le_one y)).trans
      (le_add_of_nonneg_left hc.le))
  have he : 1+b ≤ exp (abscissa y b) :=
    (show 1+b ≤ abscissa y b+1 by linarith only [hl]).trans (add_one_le_exp _)
  have hd' : 1+2*b*c y ≤ 4*b := by nlinarith
  rw [odds,div_le_div_iff₀ (by norm_num) hd]
  calc
    _ ≤ (1+b)*(4*b) := mul_le_mul_of_nonneg_left hd' (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left he h.le]

lemma atLeast (he : enters y b) : 1/2 ≤ b := by
  obtain ⟨_,hb,v,_,he,_⟩ := he
  nlinarith [neg_one_le_cos v]

lemma lowerLevels (r : ℝ) (hr : r ∈ levels) : 1/4 ≤ r := by
  obtain ⟨y,b,hy,hp,he,rfl⟩ := hr
  exact (show (1:ℝ)/4 ≤ (1+b)/4 by linarith [he.2.1]).trans
    (oddsBound hy hp he.1 (atLeast he))

/-- The crossing set is nonempty and bounded away from zero in the odds variable. -/
theorem critical : 0 < threshold := by
  exact (by norm_num : (0:ℝ) < 1/4).trans_le (le_csInf someLevel lowerLevels)

lemma oddsStrict (hy : 0 < y) (hp : y < π) (hc : 0 < c y)
    {r : ℝ} (hr : 0 < r) (hl : r < b) : odds y r < odds y b := by
  have h := hr.trans hl
  have ha := sinc_gt hy hp
  have h₁ : r/(1+2*r*c y) < b/(1+2*b*c y) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h₂ : exp (abscissa y r) < exp (abscissa y b) :=
    exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) ha)
  simpa only [odds,div_mul_eq_mul_div] using mul_lt_mul h₁ h₂.le (exp_pos _) (by positivity)

/-- Below or at the critical odds no translated root is strictly to the right. -/
theorem lowOdds (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b)
    (hk : odds y b ≤ threshold) : ¬ ahead y b := by
  intro ha
  obtain ⟨r,hr,h⟩ := (crossing hy hp hb).mp ha
  have hl : threshold ≤ odds y r := csInf_le (show BddBelow levels from ⟨_,lowerLevels⟩)
    ⟨y,r,hy,hp,hr,rfl⟩
  exact (oddsStrict hy hp hr.1 hr.2.1 h).not_ge (hk.trans hl)

/-- Above the threshold a translated root is strictly to the right for some frequency. -/
theorem highOdds {K : ℝ} (hk : threshold < K) :
    ∃ y b, 0 < y ∧ y < Real.pi ∧ 0 < c y ∧ 0 < b ∧ K = odds y b ∧ ahead y b := by
  obtain ⟨_,⟨y,b,hy,hp,hb,rfl⟩,hl⟩ := exists_lt_of_csInf_lt someLevel hk
  let u := max b (4*K)
  have hbu : b ≤ u := le_max_left _ _
  have hu : 4*K ≤ u := le_max_right _ _
  have ht : K ≤ odds y u := (show K ≤ (1+u)/4 by linarith only [hu]).trans
    (oddsBound hy hp hb.1 ((atLeast hb).trans hbu))
  have hc : ContinuousOn (odds y) (Set.Icc b u) := by
    have h₀ : ∀ x ∈ Set.Icc b u, 1+2*x*c y ≠ 0 := by
      intro x hx
      have h := hb.2.1.trans_le hx.1
      have h' := hb.1
      positivity
    exact ContinuousOn.div (by unfold abscissa; fun_prop) (by fun_prop) h₀
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hbu hc (show K ∈ Set.Icc _ _ from ⟨hl.le,ht⟩)
  have hbr := hr.1.lt_of_ne fun h => hl.ne (by rwa [h])
  have h := hb.2.1.trans hbr
  have hc' := hb.1
  exact ⟨y,r,hy,hp,hc',h,he.symm,(crossing hy hp ⟨h.le,by positivity⟩).mpr ⟨b,hb,hbr⟩⟩

end
end MayerRatios.Switch
