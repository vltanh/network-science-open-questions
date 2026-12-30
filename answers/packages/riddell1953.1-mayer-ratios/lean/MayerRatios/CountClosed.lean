module

public import MayerRatios.CountLimit

@[expose] public section

namespace MayerRatios.Counts

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {Q : ℕ → ℕ → ℝ} {a t : ℕ → ℝ} {γ b y c : ℝ}

lemma tail (hw : ∀ j, Weights (Q j)) (ha : Tendsto a atTop atTop) (ht : Tendsto t atTop atTop)
    (hp : Profiles Q a t γ) (hy : 0 < y) (hb : b < cost y) {A : Set ℝ}
    (hside : ∀ x ∈ A, (1-3/y)*y ≤ (1-3/y)*x) :
    ∀ᶠ j in atTop, event (Q j) (a j) (t j) A ≤ Real.exp (-a j * b) := by
  have h := (hp.limit ht (by positivity : 0 < 3/y)).const_sub ((1-3/y)*y)
  rw [parameter hy] at h
  filter_upwards [ha.eventually (eventually_gt_atTop 0),h.eventually (eventually_gt_nhds hb)]
    with j hj hk
  refine chernoff (hw j) hj (c := 3/y) (fun x hx => ?_)
  exact le_trans (le_of_lt hk) (sub_le_sub (hside x hx) le_rfl)

private lemma decay (ha : Tendsto a atTop atTop) {b r : ℝ} (hbr : b < r) :
    ∀ᶠ j in atTop, Real.exp (-a j * r) + Real.exp (-a j * r) ≤ Real.exp (-a j * b) := by
  filter_upwards [(ha.atTop_mul_const (sub_pos.mpr hbr)).eventually (eventually_ge_atTop 1)]
    with j hj
  rw [← two_mul,← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
  exact le_trans (by linarith only [Real.add_one_le_exp (-a j * b - -a j * r),hj] :
    (2:ℝ) ≤ Real.exp (-a j * b - -a j * r)) le_rfl

lemma closed_bound (hw : ∀ j, Weights (Q j)) (ha : Tendsto a atTop atTop)
    (ht : Tendsto t atTop atTop) (hp : Profiles Q a t γ) {F : Set ℝ} (hF : IsClosed F)
    (hb : 0 ≤ b) (h : ∀ x ∈ F, 0 < x → b < cost x) :
    ∃ b' > b, ∀ᶠ j in atTop, event (Q j) (a j) (t j) F ≤ Real.exp (-a j * b') := by
  obtain ⟨l,u,hl,hl',hu,hlc,huc,hF'⟩ := thresholds hF hb h
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hlc huc)
  obtain ⟨b',h₁,h₂⟩ := exists_between hr
  have hneg : 1-3/l ≤ 0 := sub_nonpos.mpr ((one_le_div hl).mpr hl'.le)
  have hu' : 0 < u := by linarith
  have hpos : 0 ≤ 1-3/u := sub_nonneg.mpr ((div_le_one hu').mpr hu.le)
  have hleft := tail hw ha ht hp hl (lt_min_iff.mp hr').1 (A := Set.Iic l)
    (fun x hx => mul_le_mul_of_nonpos_left hx hneg)
  have hright := tail hw ha ht hp hu' (lt_min_iff.mp hr').2 (A := Set.Ici u)
    (fun x hx => mul_le_mul_of_nonneg_left hx hpos)
  refine ⟨b',h₁,?_⟩
  filter_upwards [hleft,hright,decay ha h₂] with j hj hk he
  exact ((hw j).cover _ _ hF').trans ((add_le_add hj hk).trans he)

lemma concentrates (hw : ∀ j, Weights (Q j)) (ha : Tendsto a atTop atTop)
    (ht : Tendsto t atTop atTop) (hp : Profiles Q a t γ)
    {U : Set ℝ} (hU : IsOpen U) (hu : 3 ∈ U) :
    ∀ᶠ j in atTop, 1/2 ≤ event (Q j) (a j) (t j) U := by
  obtain ⟨r,hr,h⟩ := closed_bound hw ha ht hp hU.isClosed_compl le_rfl
    (fun y hy hp => cost_pos hp (by rintro rfl; exact hy hu))
  filter_upwards [h,(ha.atTop_mul_const hr).eventually (eventually_ge_atTop 1)] with j hj hk
  have hs : Real.exp (-a j * r) ≤ 1/2 := by
    rw [neg_mul,Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    linarith only [hk,Real.add_one_le_exp (a j*r)]
  linarith only [hj,hs,(hw j).compl (a j) (t j) U]

end
end MayerRatios.Counts
