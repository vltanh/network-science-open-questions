module

public import LateClique.Arrival

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Filter Topology

variable {d : ℕ} {M : ℕ → ℕ}

def measured (d m i : ℕ) (u : ℝ) (f : Graph (Fin m) → ℝ → ℝ) :=
  track d f (d*m/2-i) emptyGraph (center d m i + u)

def early {V : Type} (_ : Graph V) (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

lemma measured_nonneg (d m i : ℕ) (u : ℝ) (f : Graph (Fin m) → ℝ → ℝ)
    (hf : ∀ G y, 0 ≤ f G y) : 0 ≤ measured d m i u f := by
  simpa only [track_const,measured] using track_mono d (d*m/2-i) emptyGraph (center d m i + u) hf

lemma Window.rapid (h : Window M) (hd : 1 ≤ d) {u : ℝ} (hu : u < 0) :
    Tendsto (fun m => measured d m (M m) u early) atTop (𝓝 0) := by
  obtain ⟨c,hc,hc',ht⟩ := h.fast_limit hd hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun m => measured_nonneg _ _ _ _ _ (by intro G x; unfold early; split <;> simp)) ?_
  filter_upwards [h.fit hd,(h.center_large d u).eventually_gt_atTop 0] with m hs hx
  have ht := rapidExposure (V := Fin m) d (M m) (d*m/2-M m) hd hs.1
    (by rw [Fintype.card_fin]; omega) _ c hx.le hc hc'
  rw [Fintype.card_fin] at ht
  exact ht

lemma Window.few_misses (h : Window M) (hd : 2 ≤ d) :
    Tendsto (fun m => run d (indicator (fun G => ¬ singles d G)) (d*m/2-M m)
      (emptyGraph : Graph (Fin m))) atTop (𝓝 0) := by
  have hd' : 1 ≤ d := by omega
  obtain ⟨c,hc,hc',ht⟩ := h.fast_limit hd' (by norm_num : (-1:ℝ) < 0)
  have hu := ht.add ((h.width d).rexp.mul (h.miss_limit hd (-1)))
  rw [mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun m => (prob_bounds _ _ _ _).1) ?_
  filter_upwards [h.fit hd',(h.center_large d (-1)).eventually_gt_atTop 0] with m hs hx
  have hh := singles_bound (Fin m) hd' hs.1 (t := d*m/2-M m)
    (by rw [Fintype.card_fin]; omega) hx.le hc hc'
  rw [Fintype.card_fin] at hh
  exact hh

lemma slack_choice {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hq' : q < 1) :
    ∃ c z : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 ≤ z ∧ z < (1-c)*q ∧ q < (1-z)*a+z := by
  let c := min (1/4) ((1-q)*a/(4*q))
  have hc : 0 < c := lt_min (by norm_num) (by have : 0 < 1-q := sub_pos.mpr hq'; positivity)
  have hl : c ≤ 1/4 := min_le_left _ _
  have hh : c * (4*q) ≤ (1-q)*a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hq1 : 0 < c*q := by positivity
  refine ⟨c,(1-2*c)*q,hc,by linarith,mul_nonneg (by linarith) hq.le,by nlinarith,?_⟩
  nlinarith [mul_pos hq1 ha,mul_pos (sub_pos.mpr hq') ha]

lemma paid_slow {d i m : ℕ} {u z c : ℝ} (hd : 1 ≤ d) (hi : 100*d^2 ≤ i) (hm : i ≤ d*m/2)
    (hx : 0 ≤ center d m i+u) (hz : 0 ≤ z) (hz' : z < exp (-width d i))
    (hc : 0 < c) (hc' : c ≤ 1/2) :
    (exp (-width d i) - z) * measured d m i u overdue + z ≤
      exp (600*(d:ℝ)^4/i) * normalized d m i (center d m i+u) +
        d * missOne d i m (center d m i+u) / (2*i) +
        z * shortfall d m (center d m i+u) (2*i*z) c := by
  have hi0 : 0 < i := lt_of_lt_of_le (by positivity) hi
  have hh := overdue_bound (Fin m) hd hi (t := d*m/2-i)
    (by rw [Fintype.card_fin]; omega) hx (z := 2*i*z) (by positivity)
    (mul_le_mul_of_nonneg_left hz'.le (by positivity)) hc hc'
  rw [Fintype.card_fin] at hh
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*(i:ℝ))).mp
  unfold measured normalized
  convert! hh using 1
  · ring
  field_simp

lemma Window.slow (h : Window M) (hd : 2 ≤ d) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun m => measured d m (M m) u overdue) atTop (𝓝 0) := by
  have hd' : 1 ≤ d := by omega
  have hq := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  rw [tendsto_order]
  constructor
  · intro a ha
    exact .of_forall fun m => ha.trans_le (measured_nonneg _ _ _ _ _
      (by intro G x; unfold overdue; split <;> simp))
  intro a ha
  obtain ⟨c,z,hc,hc',hz,hz',ha'⟩ := slack_choice ha (Real.exp_pos _) hq
  have hz1 : z < 1 := lt_trans hz' (by nlinarith [Real.exp_pos (-u)])
  have hw := (h.width d).neg.rexp
  rw [neg_zero,Real.exp_zero] at hw
  have hw' := (((hw.sub_const z).mul_const a).add_const z)
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  have hm := h.over_estimate hd hc hc' hz'
  filter_upwards [h.fit hd',(h.center_large d u).eventually_gt_atTop 0,
    hw.eventually_const_lt hz1,hm.eventually_lt_const hb,hw'.eventually_const_lt hb']
    with m hs hx hz1 hm hw'
  have hp := paid_slow hd' hs.1 hs.2 hx.le hz hz1 hc hc'
  exact (mul_lt_mul_iff_right₀ (sub_pos.mpr hz1)).mp (lt_of_add_lt_add_right
    (lt_trans (lt_of_le_of_lt hp hm) hw'))

end LateClique
