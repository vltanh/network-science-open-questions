module

public import MayerRatios.FrontFullGeometry

@[expose] public section

namespace MayerRatios.Front.Full

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d : ℕ} {h L : ℝ}

def side (h : ℝ) (n : ℕ) := (n:ℝ) + h + 1

lemma side_pos (hh : 0 < h) (n : ℕ) : 0 < side h n := by
  unfold side
  positivity

lemma side_limit (hh : 0 < h) : Tendsto (side h) atTop atTop :=
  tendsto_atTop_mono (fun _ => (le_add_of_nonneg_right hh.le).trans
    (le_add_of_nonneg_right zero_le_one)) tendsto_natCast_atTop_atTop

lemma side_large (hd : 0 < d) (hh : 0 < h) (n : ℕ) :
    h ≤ (2 * side h n)^d / 2 := by
  have h₁ : 1 ≤ 2 * side h n := by unfold side; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine le_trans ?_ (le_self_pow₀ h₁ hd.ne')
  unfold side
  linarith [(Nat.cast_nonneg (α := ℝ) n)]

def allowance (d : ℕ) (h u L : ℝ) :=
  2 * (1 - (1-u/L)^d + h/(2*L)^d)

lemma allowance_limit (hd : 0 < d) (hh : 0 < h) (u : ℝ) :
    Tendsto (fun n => allowance d h u (side h n)) atTop (𝓝 0) := by
  have hu := (side_limit hh).const_div_atTop u
  have hp : Tendsto (fun n => (2 * side h n)^d) atTop atTop :=
    (tendsto_pow_atTop hd.ne').comp ((side_limit hh).const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub
    (((tendsto_const_nhds (x := (1:ℝ))).sub hu).pow d)).add (hp.const_div_atTop h)
  simpa only [allowance,sub_zero,one_pow,sub_self,add_zero,mul_zero] using ht.const_mul 2

lemma lost_bound (hL : 0 < L) {A : Set (Space d)} (hA : MeasurableSet A)
    {x : Space d} (hx : x ∈ centres A L h) (hv : h ≤ (2*L)^d / 2)
    (u : Space d) (hu : ‖u‖ ≤ L) :
    volume.real (Shore.Coverage.lost (A ∩ closedBall x L) u) /
      volume.real (A ∩ closedBall x L) ≤ allowance d h ‖u‖ L := by
  have hp : (2*L)^d / 2 ≤ volume.real (A ∩ closedBall x L) := by
    linarith only [(patch_volume hL.le hA hx).1,hv]
  refine (div_le_div_of_nonneg_left measureReal_nonneg (by positivity) hp).trans ?_
  refine (div_le_div_of_nonneg_right (shift_loss hx u hu) (by positivity)).trans_eq ?_
  have he : 1 - ‖u‖/L = 2*(L-‖u‖)/(2*L) := by field_simp
  rw [allowance,he,div_pow]
  field_simp

/-- Patches of increasing radius and bounded missing volume form a Følner sequence. -/
lemma patches (hd : 0 < d) (hh : 0 < h) {A : ℕ → Set (Space d)}
    (ha : ∀ n, MeasurableSet (A n)) {x : ℕ → Space d}
    (hx : ∀ n, x n ∈ centres (A n) (side h n) h) :
    folner (fun n => A n ∩ closedBall (x n) (side h n)) := by
  intro u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (allowance_limit hd hh ‖u‖) (.of_forall fun _ =>
      div_nonneg measureReal_nonneg measureReal_nonneg) ?_
  filter_upwards [(side_limit hh).eventually (eventually_ge_atTop ‖u‖)] with n hn
  exact lost_bound (side_pos hh n) (ha n) (hx n) (side_large hd hh n) u hn

end
end MayerRatios.Front.Full
