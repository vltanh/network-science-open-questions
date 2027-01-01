module

public import CliqueSubdivisions.ArmsGraph
public import CliqueSubdivisions.Simplicity

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {D k n s u : ℕ} {z η t : ℝ}

lemma surplus_enough (hz : 0 < z) (hz' : z ≤ 1/32) (hl : 24*(k:ℝ)^7 ≤ n*z^3)
    (hη : η ≤ 1/24) (hp : nearProfile s u n z η) : k^7 ≤ u := by
  have he : 1/2 ≤ Real.exp (-z) := by linarith only [Real.add_one_le_exp (-z),hz']
  have hm := (Histogram.high_means n z).2.nonneg fun i =>
    mul_nonneg (by positivity) (Histogram.degree_nonneg n hz i)
  norm_num [poissonAtom] at hm
  have hl' : (k:ℝ)^7 ≤ u := by
    linarith only [hl,hm,(abs_le.mp hp.2.2.2.2).1,mul_le_mul_of_nonneg_right he
      (show 0 ≤ n*z^3 by positivity), mul_le_mul_of_nonneg_right hη
      (show 0 ≤ n*z^3 by positivity)]
  exact_mod_cast hl'

lemma size_enough (hz : 0 < z) (hz' : z ≤ 1/32) (hl : 256 ≤ n*z^3)
    (hc : 32768*z < 1) (hd : 1280*((D:ℝ)+1)*z ≤ 1) (hη : η ≤ 1/24)
    (hp : nearProfile s u n z η) : 32 ≤ s ∧ 160*(D+1)*u ≤ s := by
  have h := Simplicity.profile_cost hz hz' hl (by linarith only [hη]) hp
  unfold simplicityCost at h
  split at h
  · rename_i hs
    have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hs.1)
    have hu := (div_le_iff₀ hs').mp ((min_le_iff.mp h).resolve_left hc.not_ge)
    have hu' : (u:ℝ) ≤ 8*z*s := by linarith only [hu]
    have hu'' : 160*((D:ℝ)+1)*u ≤ (s:ℝ) := by
      linarith only [mul_le_mul_of_nonneg_left hu' (show 0 ≤ 160*((D:ℝ)+1) by positivity),
        mul_le_mul_of_nonneg_right hd hs'.le]
    exact ⟨hs.1, by exact_mod_cast hu''⟩
  exact (hc.not_ge h).elim

lemma high_hub_limit (hD : 4 ≤ D) (ht : 0 < t) (hp : PositiveProfiles D) :
    Tendsto (fun n => prob (independent (edgeProb n D t)) (hubs (n := n) (D+1) 1))
      atTop (𝓝 0) := by
  obtain ⟨ζ,hζ,hzeta,hlarge,hDmean,htight⟩ := hp t ht
  let w (n : ℕ) : EdgeSet n → ℝ := independent (edgeProb n D t)
  have hw (n : ℕ) : ∀ S, 0 ≤ w n S := edge_nonneg n D t
  have hw₁ (n : ℕ) : ∑ S, w n S = 1 := independent_sum _ _
  have hh := core_histogram_limit w ζ hw hw₁ hζ hzeta hlarge htight
    (positive_simplicity D hp t ht)
  have hd : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ (D+1)) atTop (𝓝 0) := by
    simpa only [pow_succ,← mul_assoc,mul_zero] using hDmean.mul hzeta
  have hr : Tendsto (fun n => degreeRates n (ζ n) (D+1-4)) atTop (𝓝 0) := by
    have h := (hd.mul hzeta.neg.rexp).div_const ((D+1).factorial:ℝ)
    rw [zero_mul,zero_div] at h
    apply h.congr'
    filter_upwards with n
    rw [degreeRates,poissonAtom,show D+1-4+4 = D+1 by omega]
    ring
  have ht' : Tendsto (fun n => tail (degreeRates n (ζ n) (D+1-4)) 1) atTop (𝓝 0) := by
    have hc : Continuous (fun a => tail a 1) := by unfold tail; fun_prop
    have h := (hc.tendsto _).comp hr
    simpa only [Function.comp_def,show tail 0 1 = 0 by simp [tail]] using h
  have he := ht'.add ((hh.add ((hd.mul hzeta).mul_const 2)).const_mul 2)
  simp only [mul_zero,zero_mul,add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun n => prob_nonneg (hw n) _) ?_
  filter_upwards [hζ,hzeta.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n hz hz'
  have h := (abs_le.mp (Marginal.supply_error (D := D+1) (by omega) 1 (w n) (hw n) hz hz'.le)).2
  exact sub_le_iff_le_add'.mp h

def missed (D : ℕ) (S : EdgeSet n) :=
  hubs D (D+1) S ∧ ¬ ∃ L, Nonempty (Router (host S) (D+1) L)

lemma combine (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hz : 0 < z) (hz' : z ≤ 1/32) (hl : 256 ≤ n*z^3) (hl' : 24*(k:ℝ)^7 ≤ n*z^3)
    (hc : 32768*z < 1) (hd : 1280*((D:ℝ)+1)*z ≤ 1) (hη : η ≤ 1/24) :
    prob w (missed D) ≤ prob w (hubs (D+1) 1) +
      (prob w (fun S => ¬ nearProfile (coreSize S) (coreSurplus S) n z η) +
        prob w (failed D k)) := by
  refine (prob_add hw (B := hubs (D+1) 1)
    (C := fun S => missed D S ∧ ¬ hubs (D+1) 1 S) (fun S h h' => ⟨h,h'⟩)).trans
    (add_le_add le_rfl (prob_add hw ?_))
  rintro S ⟨⟨hb,hb'⟩,hs⟩ hn
  have hp := not_not.mp hn
  obtain ⟨hs',hu'⟩ := size_enough hz hz' hl hc hd hη hp
  exact ⟨⟨surplus_enough hz hz' hl' hη hp,hs',hu',hb,hs⟩,hb'⟩

lemma positive (hD : 4 ≤ D) (hp : PositiveProfiles D) : PositiveRouting D := by
  intro t ht
  obtain ⟨ζ,hζ,hzeta,hlarge,_,htight⟩ := hp t ht
  let w (n : ℕ) : EdgeSet n → ℝ := independent (edgeProb n D t)
  have hw (n : ℕ) : ∀ S, 0 ≤ w n S := edge_nonneg n D t
  have hw₁ (n : ℕ) : ∑ S, w n S = 1 := independent_sum _ _
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (prob_nonneg (hw n) _)
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨C,_,hC⟩ := htight (ε/3) hε'
  have hlim : Tendsto (fun k : ℕ => 16*risk D k) atTop (𝓝 0) := by
    have hl := (tendsto_natCast_atTop_atTop.const_div_atTop (1024*((D:ℝ)+1)^6)).const_mul (16:ℝ)
    rw [mul_zero] at hl
    exact hl
  obtain ⟨k,hk,herr⟩ := ((eventually_ge_atTop (65536*(D+1)^4)).and
    (hlim.eventually_lt_const hε')).exists
  have hη := (Real.tendsto_sqrt_atTop.comp hlarge).const_div_atTop C
  have hsmall := hzeta.const_mul 32768
  have hsmall' := hzeta.const_mul (1280*((D:ℝ)+1))
  rw [mul_zero] at hsmall hsmall'
  have hh := high_hub_limit hD ht hp
  filter_upwards [hζ, hzeta.eventually_lt_const (show (0:ℝ) < 1/32 by norm_num),
    hlarge.eventually (eventually_ge_atTop 256),
    hlarge.eventually (eventually_ge_atTop (24*(k:ℝ)^7)),
    hsmall.eventually_lt_const zero_lt_one, hsmall'.eventually_lt_const zero_lt_one,
    hη.eventually_lt_const (show (0:ℝ) < 1/24 by norm_num),
    hC, hh.eventually_lt_const hε'] with n hz hz' hl hl' hc hd he hbad hhi
  simp only [Function.comp_apply] at he
  have hf := finite_routing hD hk (w n) (hw n) (hw₁ n)
    (fun _ _ h => by simp only [w,independent,h])
  refine (combine (w n) (hw n) hz hz'.le hl hl' hc hd.le he.le).trans_lt ?_
  exact (add_le_add hhi.le (add_le_add hbad hf)).trans_lt (by linarith only [herr])

end

end CliqueSubdivisions.Arms
