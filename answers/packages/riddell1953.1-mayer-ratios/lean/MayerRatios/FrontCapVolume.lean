module

public import MayerRatios.FrontCapSum

@[expose] public section

namespace MayerRatios.Front.Cap

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

open Barrier

variable {a u : ℝ}
variable {d : ℕ} {f : Space d → ℝ} {A : Set (Space d)}

def rate (f : Space d → ℝ) (a u : ℝ) := a + 6*u + 2 / mass f

lemma rate_pos (hf : Repulsive f) (ha : 0 ≤ a) (hu : 0 < u) : 0 < rate f a u := by
  have hm : 0 < mass f := hf.pos
  unfold rate
  positivity

lemma centre_norm (ha : 0 ≤ a) (hu : 0 < u) (he : a+u = radius f) :
    ‖((-a:ℝ):ℂ)‖ ≤ radius f := by
  rw [Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha, ← he]
  exact le_add_of_nonneg_right hu.le

lemma local_quotient (hd : 0 < d) (hf : Repulsive f) (hA : MeasurableSet A)
    (hV : volume A ≠ ⊤) (ha : 0 ≤ a) (hu : 0 < u) (he : a+u = radius f) :
    Nonempty (Removal (centred (gasSum f A) (-a)) (2*u) (rate f a u * volume.real A)) := by
  obtain ⟨hZ,_,hb⟩ := Zeros.entire_region hf hA hV
  obtain ⟨hne,hl⟩ := (volumeExp hd hf hA hV _ (centre_norm ha hu he)).2.2.2
  refine Barrier.remove (by positivity) (by unfold centred; fun_prop) ?_ ?_
  · rw [centred, add_zero, div_self hne]
  intro z hz
  have ht : ‖((-a:ℝ):ℂ)+z‖ ≤ a+6*u := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha]
    exact add_le_add_right (by linarith) _
  rw [centred, norm_div]
  refine (div_le_div₀ (Real.exp_pos _).le (hb _) (Real.exp_pos _) hl).trans ?_
  rw [← Real.exp_sub, Real.exp_le_exp, rate]
  exact (sub_le_sub_right
    (mul_le_mul_of_nonneg_left ht (show 0 ≤ volume.real A from measureReal_nonneg))
      (-(2*volume.real A / mass f))).trans_eq (by ring)

lemma small_disk (hd : 0 < d) (hf : Repulsive f) (hA : MeasurableSet A)
    (hV : volume A ≠ ⊤) (ha : 0 ≤ a) (hu : 0 < u) (he : a+u = radius f) :
    ∀ z, ‖z‖ < u → centred (gasSum f A) (-a) z ≠ 0 := by
  intro z hz
  refine div_ne_zero ?_ (volumeExp hd hf hA hV _ (centre_norm ha hu he)).2.2.2.1
  rw [Complex.ofReal_neg]
  exact (volumeExp hd hf hA hV _ (on_disk ha he hz.le)).2.2.2.1

lemma head_estimate (hd : 0 < d) (hf : Repulsive f) (hA : MeasurableSet A)
    (hv : 0 < volume.real A) (ha : 0 ≤ a) (hu : 0 < u) (he : a+u = radius f)
    (R : Removal (centred (gasSum f A) (-a)) (2*u) (rate f a u * volume.real A))
    (N : ℕ) :
    headSum f A (a+5*u/4) N ≤ 36*(rate f a u * volume.real A) + R.k * factorCost N := by
  have hV := (ENNReal.toReal_pos_iff.mp hv).2.ne
  obtain ⟨hs,hb⟩ := cluster_mass hd hf hA hV
  rw [← he] at hs hb
  have hh := mul_pos (rate_pos hf ha hu) hv
  refine partial_bound ha hu hh hs (hb.trans ?_) ?_ N
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (show 0 ≤ a + 6*u by positivity)) hv.le
  apply log_coefficient hu hh R (small_disk hd hf hA hV ha hu he) (signed_zero _ _)
  filter_upwards [ball_mem_nhds (0:ℂ) hu] with z hz
  exact centre_expansion hd hf hA hV ha hu he (mem_ball_zero_iff.mp hz).le

lemma count (hd : 0 < d) (hf : Repulsive f) (hA : MeasurableSet A)
    (hv : 0 < volume.real A) (ha : 0 ≤ a) (hu : 0 < u) (he : a+u = radius f)
    {ε : ℝ} (hε : 3*u < ε) {N : ℕ}
    (hb : (36*rate f a u + 1) * volume.real A ≤ headSum f A (a+5*u/4) N) :
    zerosAtLeast (gasSum f A) (ball (-(radius f : ℂ)) ε) ((factorCost N)⁻¹*volume.real A) := by
  have hV := (ENNReal.toReal_pos_iff.mp hv).2.ne
  obtain ⟨R⟩ := local_quotient hd hf hA hV ha hu he
  have hn := (volumeExp hd hf hA hV _ (centre_norm ha hu he)).2.2.2.1
  refine translated_zeros hn R univ ?_ ?_
  · rw [card_univ, Fintype.card_fin, inv_mul_le_iff₀ (cost_pos N)]
    have h := hb.trans (head_estimate hd hf hA hv ha hu he R N)
    linarith
  intro i _
  rw [mem_ball, dist_eq_norm, ← he, Complex.ofReal_neg, Complex.ofReal_add,
    show -(a:ℂ)+ -(R.w i)⁻¹ - -((a:ℂ)+u) = (u:ℂ)+ -(R.w i)⁻¹ by ring]
  refine (norm_add_le _ _).trans_lt ?_
  rw [Complex.norm_real, Real.norm_of_nonneg hu.le]
  linarith [(R.roots i).2]

end
end MayerRatios.Front.Cap
