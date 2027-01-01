module

public import CliqueSubdivisions.BareRegular
public import CliqueSubdivisions.Far

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real

variable {g δ z A Q L : ℝ} {J B : ℕ}

lemma distance_eventually (hδ : 0 < δ) :
    ∀ᶠ g : ℝ in atTop, 256 ≤ g ∧ 2 ≤ g^δ ∧ 4*log g+1 ≤ δ*g/2 := by
  have h₁ : Tendsto (fun g : ℝ => log g / g) atTop (𝓝 0) := by
    simpa only [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have h₂ := (h₁.const_mul 4).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id)
  rw [mul_zero,add_zero] at h₂
  filter_upwards [eventually_ge_atTop 256,(tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 2),
    h₂.eventually_le_const (half_pos hδ)] with g hg hh h
  have hg₀ : 0 < g := by linarith only [hg]
  refine ⟨hg,hh,?_⟩
  change 4 * (log g/g) + 1/g ≤ δ/2 at h
  field_simp at h
  linarith only [h]

lemma distance_denominator (hδ : 0 < δ) (hz : 0 < z) (hs : z ≤ 1)
    (hg : 1 ≤ g) (hl : 4*log g+1 ≤ δ*g/2) (hA : (1-δ/100)*g/z ≤ A)
    (hJ : (J:ℝ) ≤ (1-8*δ)*(2*log g/z)) :
    (1-δ)*g ≤ (A-2*J-1)*z := by
  have h₁ : (J:ℝ) ≤ 2*log g/z :=
    hJ.trans (mul_le_of_le_one_left (div_nonneg (by linarith only [log_nonneg hg]) hz.le)
      (by linarith))
  have hg₀ := zero_lt_one.trans_le hg
  linarith only [(le_div_iff₀ hz).mp h₁,(div_le_iff₀ hz).mp hA,hs,hl,mul_pos hδ hg₀]

lemma distance_ratio (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (hg : 1 ≤ g)
    (hL : (1-δ)*g ≤ L*z) :
    (1+δ/100)*g/2 ≤ L*((1+2*δ)*z/2) := by
  have he : (1+δ/100) ≤ (1-δ)*(1+2*δ) := by
    linarith only [hδ,mul_le_mul_of_nonneg_right hδ' hδ.le]
  linarith only [mul_le_mul_of_nonneg_right he (zero_le_one.trans hg),
    mul_le_mul_of_nonneg_right hL (show 0 ≤ 1+2*δ by positivity)]

lemma distance_power (hδ : 0 < δ) (hg : 1 ≤ g) (hz : 0 < z)
    (hJ : (J:ℝ) ≤ (1-8*δ)*(2*log g/z)) :
    ((1+2*δ)*z/2+1)^J ≤ g^(1-6*δ) := by
  have h₁ := pow_le_pow_left₀ (show (0:ℝ) ≤ (1+2*δ)*z/2+1 by positivity)
    (add_one_le_exp _) J
  refine h₁.trans ?_
  rw [← exp_natCast_mul,rpow_def_of_pos (zero_lt_one.trans_le hg),exp_le_exp]
  have h₂ := mul_le_mul_of_nonneg_right hJ (show (0:ℝ) ≤ (1+2*δ)*z/2 by positivity)
  rw [show (1-8*δ)*(2*log g/z)*((1+2*δ)*z/2) =
    (1-8*δ)*(1+2*δ)*log g by field_simp] at h₂
  linarith only [h₂,mul_nonneg (sq_nonneg δ) (log_nonneg hg)]

lemma distance_series (hδ : 0 < δ) (hg : 1 ≤ g) (hz : 0 < z)
    (hJ : (J:ℝ) ≤ (1-8*δ)*(2*log g/z))
    (hL : 0 < L) (hQ : 0 ≤ Q) (hq : Q ≤ (1+δ/100)*g/2)
    (hr : (1+δ/100)*g/2 ≤ L*((1+2*δ)*z/2)) :
    (∑ j ∈ range J, (1+Q/L)^j) / L ≤ 2*g^(1-6*δ)/g := by
  let x := (1+2*δ)*z/2
  have hx : 0 < x := by unfold x; positivity
  have hg' := zero_lt_one.trans_le hg
  have hq' : Q/L ≤ x := (div_le_iff₀ hL).mpr ((hq.trans hr).trans_eq (mul_comm L x))
  have hlo : g ≤ 2 * (L*x) := by
    unfold x
    linarith only [hr,mul_pos hδ hg']
  let F := ∑ j ∈ range J, (x+1)^j
  have hF : 0 ≤ F := sum_nonneg fun j _ => by positivity
  have h₁ : F*x ≤ g^(1-6*δ) :=
    (le_add_of_nonneg_right zero_le_one).trans
      ((geom_sum_mul_add x J).le.trans (distance_power hδ hg hz hJ))
  calc
    _ ≤ F / L := div_le_div_of_nonneg_right (sum_le_sum fun j _ =>
      pow_le_pow_left₀ (by positivity) (by linarith only [hq']) _) hL.le
    _ ≤ _ := by
      rw [div_le_div_iff₀ hL hg']
      linarith only [mul_le_mul_of_nonneg_left hlo hF,mul_le_mul_of_nonneg_left h₁ hL.le]

lemma distance_prefactor (hδ : 0 < δ) (hg : 1 ≤ g) (ht : 2 ≤ g^δ)
    (hb : (B:ℝ) ≤ g^(δ/16)) :
    (B:ℝ)^4 * (2*g^(1-6*δ)/g) ≤ g^(-δ/3) := by
  have hg' := zero_lt_one.trans_le hg
  calc
    _ ≤ (g^(δ/16))^4 * (g^δ*g^(1-6*δ)/g) := by gcongr
    _ = g^(-19*δ/4) := by
      rw [← rpow_mul_natCast hg'.le,← rpow_add hg',← mul_div_assoc,← rpow_add hg',
        ← rpow_sub_one hg'.ne']
      push_cast
      congr 1
      ring
    _ ≤ _ := rpow_le_rpow_of_exponent_le hg (by linarith)

lemma distance_scalar (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (hg : 1 ≤ g) (ht : 2 ≤ g^δ)
    (hz : 0 < z) (hs : z ≤ 1) (hl : 4*log g+1 ≤ δ*g/2)
    (hb : (B:ℝ) ≤ g^(δ/16)) (hJ : (J:ℝ) ≤ (1-8*δ)*(2*log g/z))
    (hA : (1-δ/100)*g/z ≤ A) (hQ : 0 ≤ Q) (hq : Q ≤ (1+δ/100)*g/2) :
    2*J+1 < A ∧ shortBound B B J A Q ≤ g^(-δ/3) := by
  have hL := distance_denominator hδ hz hs hg hl hA hJ
  have hL' : 0 < A-2*J-1 := pos_of_mul_pos_left
    ((mul_pos (by linarith only [hδ']) (zero_lt_one.trans_le hg)).trans_le hL) hz.le
  have h₀ := distance_series hδ hg hz hJ hL' hQ hq (distance_ratio hδ hδ' hg hL)
  refine ⟨by linarith only [hL'],?_⟩
  apply le_trans _ (distance_prefactor hδ hg ht hb)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₀ (pow_nonneg (Nat.cast_nonneg _) _))
  unfold shortBound
  exact le_of_eq (by ring)

end

end CliqueSubdivisions.Bare
