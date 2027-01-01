module

public import CliqueSubdivisions.ForestTight
public import CliqueSubdivisions.Arms

/-! Fit the saddle parameter to the independent graph at positive time
by inverting n times the edge odds. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real

variable {n D : ℕ} {b z t : ℝ}

lemma solve_exists (hb : 0 < b) (hb' : b ≤ 1/4) :
    ∃ z ∈ Set.Icc b (2*b), parameter z = 1+b := by
  have hc : ContinuousOn parameter (Set.Icc b (2*b)) :=
    fun v hv => (continuity (hb.trans_le hv.1)).continuousWithinAt
  have hl : parameter b ≤ 1+b := by
    linarith only [parameter_upper hb,mul_le_mul_of_nonneg_left hb' hb.le,hb]
  have hu : 1+b ≤ parameter (2*b) := by
    linarith only [parameter_lower (show 0 < 2*b by positivity) (by linarith only [hb'])]
  exact intermediate_value_Icc (by linarith only [hb]) hc ⟨hl,hu⟩

def solve (b : ℝ) :=
  if h : 0 < b ∧ b ≤ 1/4 then (solve_exists h.1 h.2).choose else 1

lemma solve_spec (hb : 0 < b) (hb' : b ≤ 1/4) :
    0 < solve b ∧ solve b ≤ 2*b ∧ 2*b-8*b^2 ≤ solve b ∧ parameter (solve b) = 1+b := by
  rw [solve,dite_eq_left (And.intro hb hb')]
  let z := (solve_exists hb hb').choose
  obtain ⟨⟨hl,hu⟩,he⟩ := (solve_exists hb hb').choose_spec
  have hz := hb.trans_le hl
  refine ⟨hz,hu,?_,he⟩
  linarith only [he,parameter_upper hz,pow_le_pow_left₀ hz.le hu 2]

def factorD (D n : ℕ) := (n:ℝ)^(1/(D:ℝ))

lemma factor_grows (hD : 4 ≤ D) : Tendsto (factorD D) atTop atTop := by
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  exact (tendsto_rpow_atTop (show 0 < 1/(D:ℝ) by positivity)).comp tendsto_natCast_atTop_atTop

lemma factor_pos (hn : 0 < n) (D : ℕ) : 0 < factorD D n := by unfold factorD;positivity

lemma exponent_small (hD : 4 ≤ D) : 1/(D:ℝ) * ((3:ℕ):ℝ) < 1 := by
  have hd : (4:ℝ) ≤ D := by exact_mod_cast hD
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith : (0:ℝ)<D)]
  push_cast
  linarith

lemma root_relative (hD : 4 ≤ D) :
    Tendsto (fun n : ℕ => (n:ℝ) / (factorD D n)^3 / log n) atTop atTop := by
  let r : ℝ := 1 - 1/(D:ℝ)*((3:ℕ):ℝ)
  have hr : 0 < r := sub_pos.mpr (exponent_small hD)
  have he : Tendsto (fun n : ℕ => log n / (n:ℝ)^r) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_pos (log_pos (by exact_mod_cast hn)) (rpow_pos_of_pos
      (Nat.cast_pos.mpr (show 0 < n by omega)) _)
  apply (tendsto_inv_nhdsGT_zero.comp he).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by positivity
  change (log n/(n:ℝ)^r)⁻¹ = _
  unfold r
  rw [inv_div,rpow_sub hn',rpow_one,rpow_mul_natCast hn'.le]
  rfl

def excess (n D : ℕ) (t : ℝ) :=
  (n:ℝ)*edgeProb n D t / (1-edgeProb n D t) - 1

lemma scale_edge (hD : 4 ≤ D) (ht : 0 < t) :
    Tendsto (fun n => excess n D t * factorD D n) atTop (𝓝 t) := by
  let p n := edgeProb n D t
  have hs : Tendsto (fun n : ℕ => ((n:ℝ)*p n-1)*factorD D n) atTop (𝓝 t) :=
    tendsto_const_nhds.congr' ((edge_scale D hD t ht).mono fun _ h => h.symm)
  have hm : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop (𝓝 1) := by
    have he := (hs.div_atTop (factor_grows hD)).add_const 1
    rw [zero_add] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [mul_div_cancel_right₀ _ (factor_pos hn D).ne',sub_add_cancel]
  have hp : Tendsto p atTop (𝓝 0) := by
    apply (hm.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (show (n:ℝ) ≠ 0 by positivity)
  have hf : Tendsto (fun n => p n*factorD D n) atTop (𝓝 0) := by
    have hd : 0 < 1-1/(D:ℝ) := by
      have hd' : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
      have h := exponent_small hD
      push_cast at h
      linarith only [h,show 0 < 1/(D:ℝ) by positivity]
    have hg := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    apply (hm.div_atTop hg).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by positivity
    simp only [Function.comp_apply,rpow_sub hn',rpow_one,factorD]
    field_simp
  have he := (hs.add hf).div (hp.const_sub 1) (by norm_num : (1:ℝ)-0 ≠ 0)
  rw [add_zero,sub_zero,div_one] at he
  apply he.congr'
  filter_upwards [hp.eventually_lt_const zero_lt_one] with n hn
  change _ = ((n:ℝ)*p n/(1-p n)-1)*factorD D n
  rw [Pi.div_apply]
  have hh := (sub_pos.mpr hn).ne'
  field_simp
  ring

lemma scale_solve (hD : 4 ≤ D) (ht : 0 < t) :
    let ζ := fun n => solve (excess n D t)
    (∀ᶠ n in atTop, 0 < ζ n) ∧ Tendsto ζ atTop (𝓝 0) ∧
    Tendsto (fun n => ζ n*factorD D n) atTop (𝓝 (2*t)) ∧
    (∀ᶠ n in atTop, parameter (ζ n) = 1+excess n D t) := by
  let b n := excess n D t
  have hs := scale_edge hD ht
  have hb : Tendsto b atTop (𝓝 0) := by
    apply (hs.div_atTop (factor_grows hD)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_right₀ _ (factor_pos hn D).ne'
  have hp : ∀ᶠ n in atTop, 0 < solve (b n) ∧ solve (b n) ≤ 2*b n ∧
      2*b n-8*(b n)^2 ≤ solve (b n) ∧ parameter (solve (b n)) = 1+b n := by
    filter_upwards [hs.eventually_const_lt ht,eventually_gt_atTop 0,
      hb.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)] with n he hn h
    exact solve_spec (pos_of_mul_pos_left he (factor_pos hn D).le) h.le
  refine ⟨hp.mono (fun _ h => h.1),?_,?_,hp.mono (fun _ h => h.2.2.2)⟩
  · have hu := hb.const_mul 2
    rw [mul_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (hp.mono fun _ h => h.1.le) (hp.mono fun _ h => h.2.1)
  have hu := hs.const_mul 2
  have hl := hu.sub ((hb.mul hs).const_mul 8)
  rw [zero_mul,mul_zero,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hp,eventually_gt_atTop 0] with n he hn
    have hh := mul_le_mul_of_nonneg_right he.2.2.1 (factor_pos hn D).le
    unfold b at hh ⊢
    linarith only [hh]
  filter_upwards [hp,eventually_gt_atTop 0] with n he hn
  exact (mul_le_mul_of_nonneg_right he.2.1 (factor_pos hn D).le).trans_eq (mul_assoc _ _ _)

lemma fit_probability (hn : 0 < n) (hz : 0 < z)
    (he : parameter z = 1 + excess n D t) : probAt n z = edgeProb n D t := by
  let p := edgeProb n D t
  have hp : parameter z = n*p/(1-p) := by rw [he,excess]; unfold p; ring
  have hn' : 0 < (n:ℝ) := by positivity
  have hpn : 1-p ≠ 0 := by
    intro h
    rw [h,div_zero] at hp
    exact (parameter_pos hz).ne' hp
  rw [prob_at hn hz]
  have hpos := parameter_pos hz
  rw [div_eq_iff (by positivity)]
  change parameter z/n = p*(1 + parameter z/n)
  rw [hp]
  field_simp
  ring

lemma profiles (hD : 4 ≤ D) : PositiveProfiles D := by
  intro t ht
  let ζ := fun n => solve (excess n D t)
  obtain ⟨hζ,hz,hfit,he⟩ := scale_solve hD ht
  have hm : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^D) atTop (𝓝 ((2*t)^D)) := by
    apply (hfit.pow D).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [mul_pow,factorD,← rpow_mul_natCast (Nat.cast_nonneg n),
      div_mul_cancel₀ _ hD'.ne',rpow_one,mul_comm]
  have hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3/log n) atTop atTop := by
    apply ((hfit.pow 3).pos_mul_atTop (by positivity) (root_relative hD)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp := factor_pos hn D
    change (ζ n*factorD D n)^3 * _ = _
    field_simp
  refine ⟨ζ,hζ,hz,grows hg,hm,?_⟩
  intro ε hε
  obtain ⟨C,hC,hC'⟩ := concentration hζ hz hg ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hζ,he,hC',eventually_gt_atTop 0] with n hz' he' h' hn
  rw [fit_probability hn hz' he'] at h'
  exact h'

end

end CliqueSubdivisions.Forest
