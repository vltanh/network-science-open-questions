module

public import CliqueSubdivisions.BareRegularFinite

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

theorem typical (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) (hp : TightProfiles w z) :
    Tendsto (fun n => prob (w n) (fun S => ¬ Regular (z n) δ S)) atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ := exists_nat_gt (16/δ)
  let p := a+2
  have hp' : 2 ≤ p := by unfold p; omega
  have he : 1 ≤ δ/16 * (p:ℝ) := by
    have ht : (a:ℝ) ≤ p := by exact_mod_cast (show a ≤ p by unfold p; omega)
    linarith only [(div_lt_iff₀ hδ).mp (ha.trans_le ht)]
  let q := max 1 (128/δ)
  have hq : 1 ≤ q := le_max_left _ _
  have hq' := zero_lt_one.trans_le hq
  have hqδ : 128 ≤ q*δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  have hb := band_eventually hz hs hg
  have hm := (hs.const_mul (2*q * 4^p)).add ((full_histogram z w hz hs hw).const_mul 2)
  rw [mul_zero, mul_zero, add_zero] at hm
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b h
    filter_upwards [hw, hb] with n h₁ h₂
    exact h.trans_le (prob_nonneg (h₁.law h₂).nonneg _)
  intro ε hε
  obtain ⟨C, _, hC⟩ := hp (ε/2) (half_pos hε)
  have ht : Tendsto (fun n => C / Real.sqrt (n*z n^3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hg)
  have hd : 0 < δ/128 := by positivity
  filter_upwards [hw, hb, hC, hm.eventually_lt_const (half_pos hε),
    hs.eventually_le_const (by positivity : (0:ℝ) < 1/(2*2^p)), hs.eventually_le_const hd,
    ht.eventually_le_const hd, ht.eventually_le_const (by norm_num : (0:ℝ) < 1/24),
    (roots_grow hδ hg).eventually (eventually_ge_atTop 3),
    hg.eventually (eventually_ge_atTop 1)] with n h b hc hu hz' hzδ hη hη' hr h₁
  have hm' := (core_moment_tail p hq' b.count b.pos hz' (w n)).trans_lt hu
  refine lt_of_le_of_lt ?_ ((add_lt_add_of_le_of_lt hc hm').trans_eq (add_halves ε))
  refine prob_add (h.law b).nonneg fun S hf ha' => ?_
  by_contra hm₀
  have hm₁ : (coreMoment p S:ℝ) ≤ surplusScale n (z n)/q := le_of_not_gt hm₀
  have hg' : 0 ≤ surplusScale n (z n) := zero_le_one.trans h₁
  refine hf (regular_of_profile hp' he b.center hzδ h₁ hr hη hη' (not_not.mp ha')
    (hm₁.trans ?_) (hm₁.trans (div_le_self hg' hq)))
  rw [div_le_iff₀ hq']
  linarith only [mul_le_mul_of_nonneg_right hqδ hg']

end Bare
end CliqueSubdivisions
