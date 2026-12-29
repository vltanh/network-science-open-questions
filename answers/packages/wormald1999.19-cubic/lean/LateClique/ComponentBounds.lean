module

public import LateClique.CostComparison

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {k m d i I j t : ℕ} {G : Graph (Fin k)} {J : Graph (Fin m)}
  {x y : Fin k} {v w : Fin m}

variable {z : ℝ} {E : Graph (Fin k ⊕ Fin m) → Prop}

variable {M : ℕ}

variable {a ε η u y' : ℝ}


def scaledGain (d k m : ℕ) : ℝ := costScale d m ^ k * outsideGain d k m

def scaledTarget (d k M : ℕ) (a : ℝ) : ℝ :=
  ((d-1).factorial:ℝ)^k * (((2*M:ℕ):ℝ)^k * a)

lemma costScale_pos (d : ℕ) (hm : 1 < m) : 0 < costScale d m := by
  have hl : 0 < log m := Real.log_pos (by exact_mod_cast hm)
  unfold costScale
  positivity

lemma center_power (d k : ℕ) (hm : 1 < m) (hM : 1 ≤ M) :
    costScale d m ^ k * exp (-(k:ℝ)*center d m M) =
      ((d-1).factorial:ℝ)^k * ((2*M:ℕ):ℝ)^k := by
  have hl : 0 < log m := Real.log_pos (by exact_mod_cast hm)
  rw [neg_mul,← mul_neg,Real.exp_natCast_mul,center,Real.exp_neg,
    Real.exp_log (by positivity),← mul_pow,← mul_pow,costScale]
  congr 1
  push_cast
  field_simp

lemma scaled_lower (hd : 3 ≤ d) (he : onSides E) (hem : Even (d*m))
    (hn : 1 < m) (hM : 100*d^2 ≤ M) (hm : M ≤ d*m/2)
    (ha : endCost d M E a) (ε : ℝ) :
    exp (-stageCost d k M) * exp (-(k:ℝ)*ε) * scaledTarget d k M a *
      clockSuccess d m M ε ≤ costScale d m ^ k * process d E := by
  have hp : 1 ≤ M := le_trans (show 0 < 100*d^2 by positivity) hM
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (direct_lower hd he hem hM hm ha ε)
    (pow_nonneg (costScale_pos d hn).le k))
  have h := center_power d k hn hp
  exact le_of_eq (by
    rw [scaledTarget,← mul_assoc _ _ a,← h]
    ring)

lemma scaled_upper (hd : 3 ≤ d) (hk : 1 ≤ k) (he : onSides E) (hem : Even (d*m))
    (hn : 1 < m) (h : ample d*k ≤ m) (hM : baseIndex d k ≤ M) (hm : M ≤ d*m/2)
    (ha : endCost d M E a) (ha' : 0 ≤ a) (ε : ℝ) (hη : 0 < η) :
    costScale d m ^ k * process d E ≤ exp (stageCost d k M) *
      (exp (k*ε) * scaledTarget d k M a + scaledGain d k m * failureCost d m M ε η) +
        remainderCost d k (baseIndex d k) M * scaledGain d k m := by
  have hp := (base_wide hd hk).pos.trans hM
  refine le_trans (mul_le_mul_of_nonneg_left (direct_upper hd hk he hem h hM hm ha ha' ε hη)
    (pow_nonneg (costScale_pos d hn).le k)) ?_
  exact le_of_eq (by
    rw [scaledTarget,← mul_assoc (((d-1).factorial:ℝ)^k) _ a,← center_power d k hn hp,scaledGain]
    ring)

lemma scaledGain_eq (hd : 3 ≤ d) (hk : 1 ≤ k) (h : ample d*k ≤ m) :
    scaledGain d k m =
      (isolationPrice d * baseMass d * k * (log m / log ((m:ℝ)/k))^(d-1))^k := by
  obtain ⟨hm,hl,_⟩ := ample_bounds hk h
  rw [scaledGain,outsideGain,anchor_exp hd hk h,costScale,← mul_pow,div_pow]
  congr 1
  field_simp

open Filter Topology

lemma ample_eventually (d k : ℕ) : ∀ᶠ m : ℕ in atTop, ample d*k ≤ m :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

lemma scaledGain_limit (hd : 3 ≤ d) (hk : 1 ≤ k) :
    Tendsto (fun m => scaledGain d k m) atTop (𝓝 ((isolationPrice d*baseMass d*k)^k)) := by
  have h1 := (log_nat_large.const_div_atTop (log k)).const_sub 1
  rw [sub_zero] at h1
  have h2 : Tendsto (fun m : ℕ => log ((m:ℝ)/k) / log m) atTop (𝓝 1) := by
    apply h1.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ),log_nat_large.eventually_gt_atTop 0] with m hm hl
    rw [Real.log_div (by positivity) (by positivity),sub_div,div_self hl.ne']
  have h3 := (((h2.inv₀ one_ne_zero).pow (d-1)).const_mul
    (isolationPrice d*baseMass d*k)).pow k
  simp only [inv_div,inv_one,one_pow,mul_one] at h3
  exact h3.congr' (by filter_upwards [ample_eventually d k] with m hm using
    (scaledGain_eq hd hk hm).symm)

lemma remainder_limit (d k : ℕ) {I : ℕ} (hI : 1 ≤ I) :
    Tendsto (fun m => remainderCost d k I (cutoffIndex m)) atTop (𝓝 0) := by
  have ht := cutoff_window.real.atTop_div_const (show 0 < (I:ℝ) by positivity)
  have hl := Real.tendsto_log_atTop.comp ht
  have hb := tendsto_neg_atTop_atBot.comp (hl.atTop_div_const (by norm_num : (0:ℝ) < 6))
  simpa only [Function.comp_apply,mul_zero,remainderCost,decay,neg_div]
    using (Real.tendsto_exp_atBot.comp hb).const_mul (ceilingCost d k I)

lemma stage_limit (d k : ℕ) :
    Tendsto (fun m => stageCost d k (cutoffIndex m)) atTop (𝓝 0) :=
  cutoff_window.real.const_div_atTop _

end LateClique
