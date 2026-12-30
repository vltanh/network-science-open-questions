module

public import SparseColours.ProfileScale
public import SparseColours.LocalLower
public import SparseColours.RelativeMass

/-! Tail limits and Gaussian estimates on the density. -/

@[expose] public section
open Filter Topology Set
noncomputable section

namespace SparseColours.Profiles

open Occ
open Real (sqrt exp)

variable {q : ℕ} [NeZero q] {R n r : ℕ} {V b B c C x : ℝ}

private lemma mean_le_index (hn : 1 ≤ n) (hz : 0 ≤ coordinate q n r x) :
    meanAt q n r ≤ (profileIndex q n r x:ℝ) := by
  rw [coordinate, le_div_iff₀ (by positivity), zero_mul, sub_nonneg] at hz
  exact hz

private lemma lower_tail (hn : 1 ≤ n)
    (hv : CrossLaw (meanAt q n r) V n (failureProb (Fin n) q r))
    (hz : coordinate q n r x ≤ 0) :
    coordinate q n r x ^ 2 * meshProfile q n r 0 x ≤ V := by
  rw [coordinate, div_le_iff₀ (by positivity), zero_mul, sub_nonpos] at hz
  rw [coordinate_sq, div_mul_eq_mul_div, div_le_iff₀ (by positivity), sub_sq_comm]
  simpa [meshProfile] using hv.below _ hz

private lemma upper_tail (hn : 1 ≤ n)
    (hv : CrossLaw (meanAt q n r) V n (failureProb (Fin n) q r))
    (hz : 0 ≤ coordinate q n r x) :
    coordinate q n r x ^ 2 * (1 - meshProfile q n r 0 x) ≤ V := by
  rw [coordinate_sq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  simpa [meshProfile] using hv.above _ (mean_le_index hn hz)

lemma endpoints (hq : 3 ≤ q) {ρ r : ℕ → ℕ} {F : ℝ → ℝ} (hρ : Tendsto ρ atTop atTop)
    (hr : ∀ᶠ j in atTop, r j ≤ R*ρ j)
    (hz : ∀ x, Tendsto (fun j => coordinate q (ρ j) (r j) x) atTop (𝓝 x))
    (hf : ∀ x, Tendsto (fun j => meshProfile q (ρ j) (r j) 0 x) atTop (𝓝 (F x))) :
    Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) := by
  obtain ⟨Γ,V,_,he⟩ := enclosures hq R
  have hv : ∀ᶠ j in atTop, CrossLaw (meanAt q (ρ j) (r j)) V (ρ j)
      (failureProb (Fin (ρ j)) q (r j)) := by
    filter_upwards [hρ.eventually he, hr] with j hj hr'
    simpa only [Fintype.card_fin] using (hj (r j) hr').law
  have hp : ∀ x, F x ∈ Icc (0:ℝ) 1 := fun x =>
    isClosed_Icc.mem_of_tendsto (hf x) (Eventually.of_forall fun j => probability _ _ _ x)
  have hn := hρ.eventually (eventually_ge_atTop 1)
  have ht : Tendsto (fun x : ℝ => V / x^2) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop V
  constructor
  · have ht' : Tendsto (fun x : ℝ => V / x^2) atBot (𝓝 0) := by
      simpa [Function.comp_def] using ht.comp tendsto_neg_atBot_atTop
    refine squeeze_zero' (Eventually.of_forall fun x => (hp x).1) ?_ ht'
    filter_upwards [eventually_lt_atBot 0] with x hx
    rw [le_div_iff₀ (sq_pos_of_ne_zero hx.ne), mul_comm]
    apply le_of_tendsto (((hz x).pow 2).mul (hf x))
    filter_upwards [hn,hv,(hz x).eventually_lt_const hx] with j hn' hv' hz'
    exact lower_tail hn' hv' hz'.le
  · have h1 : Tendsto (fun x => 1 - F x) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun x => sub_nonneg.mpr (hp x).2) ?_ ht
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [le_div_iff₀ (by positivity), mul_comm]
      apply le_of_tendsto (((hz x).pow 2).mul ((hf x).const_sub 1))
      filter_upwards [hn,hv,(hz x).eventually_const_lt hx] with j hn' hv' hz'
      exact upper_tail hn' hv' hz'.le
    simpa using h1.const_sub 1

private lemma gaussian_mono (hb : 0 ≤ b) (hbc : b ≤ c) (hCB : C ≤ B) :
    b * exp (-B * x^2) ≤ c * exp (-C * x^2) :=
  mul_le_mul hbc (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hCB) (sq_nonneg _)))
    (Real.exp_pos _).le (hb.trans hbc)

private lemma mass_bounds (hn : 1 ≤ n)
    (hm : let p := failureProb (Fin n) q r (profileIndex q n r x + 1) -
        failureProb (Fin n) q r (profileIndex q n r x)
      c * exp (-C * ((profileIndex q n r x:ℝ) - meanAt q n r)^2 / n) / sqrt n ≤ p ∧
        p ≤ C / sqrt n) :
    c * exp (-C * coordinate q n r x ^ 2) ≤ meshProfile q n r 1 x ∧
      meshProfile q n r 1 x ≤ C := by
  have hp : 0 < sqrt n := by positivity
  rw [coordinate_sq, ← mul_div_assoc]
  simp only [meshProfile, pow_one, Function.iterate_one, fwdDiff]
  rw [mul_comm (sqrt n)]
  exact ⟨(div_le_iff₀ hp).mp hm.1, (le_div_iff₀ hp).mp hm.2⟩

lemma density (hq : 3 ≤ q) (R : ℕ) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
      ∀ {ρ r : ℕ → ℕ} {F : ℝ → ℝ}, Tendsto ρ atTop atTop →
      (∀ᶠ j in atTop, r j ≤ R*ρ j) →
      (∀ x, Tendsto (fun j => coordinate q (ρ j) (r j) x) atTop (𝓝 x)) →
      (∀ x, Tendsto (fun j => meshProfile q (ρ j) (r j) 1 x) atTop (𝓝 (deriv F x))) →
      ∀ x : ℝ, b * exp (-B*x^2) ≤ deriv F x ∧
        (0 ≤ x → deriv F x ≤ B * exp (-b*x^2)) := by
  obtain ⟨c,C,δ,hc,hC,hδ,hm⟩ := local_mass q hq R
  obtain ⟨d,D,η,hd,hD,hη,hl⟩ := late_mass q hq R
  refine ⟨min c d, max C D, lt_min hc hd, lt_max_of_lt_left hC, ?_⟩
  intro ρ r F hρ hr hz hf x
  have hn := hρ.eventually (eventually_ge_atTop 1)
  have h : ∀ᶠ j in atTop,
      c * exp (-C * coordinate q (ρ j) (r j) x ^ 2) ≤ meshProfile q (ρ j) (r j) 1 x ∧
        meshProfile q (ρ j) (r j) 1 x ≤ C := by
    filter_upwards [hn, hr, hρ.eventually hm, within_window hδ hρ (hz x)] with j hn' hr' hj hx
    exact mass_bounds hn' (hj _ hr' _ hx)
  constructor
  · refine (gaussian_mono (lt_min hc hd).le (min_le_left _ _) (le_max_left _ _)).trans ?_
    exact le_of_tendsto_of_tendsto ((((hz x).pow 2).const_mul (-C)).rexp.const_mul c)
      (hf x) (h.mono fun _ hj => hj.1)
  · intro hx
    rcases hx.eq_or_lt with hx|hx
    · have hu := (le_of_tendsto (hf x) (h.mono fun _ hj => hj.2)).trans (le_max_left C D)
      simpa [← hx] using hu
    · refine le_trans ?_ (gaussian_mono hD.le (le_max_right _ _) (min_le_right _ _))
      apply le_of_tendsto_of_tendsto (hf x) ((((hz x).pow 2).const_mul (-d)).rexp.const_mul D)
      filter_upwards [hn, hr, hρ.eventually hl, within_window hη hρ (hz x),
        (hz x).eventually_const_lt hx] with j hn' hr' hj hy hz'
      have he := (hj _ hr' _ (mean_le_index hn' hz'.le) ((le_abs_self _).trans hy)).2
      rw [coordinate_sq]
      simpa only [meshProfile, pow_one, Function.iterate_one, fwdDiff] using he

end SparseColours.Profiles
