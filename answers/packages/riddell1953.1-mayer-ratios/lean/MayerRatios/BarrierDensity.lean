module

public import MayerRatios.BarrierRate
public import MayerRatios.BarrierVitali

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Metric
open scoped ComplexConjugate

variable {κ : Fluid} {r a R b ε : ℝ} {P : ℂ → ℂ} {z : ℂ}

lemma counts {δ : ℝ}
    (hf : Repulsive κ.f)
    (hl : κ.Laplace) (ha : R < a) (hP : realRoot κ a R P)
    (hA : AnalyticOnNhd ℂ P (ball (a:ℂ) R)) (hr : r < R)
    (hwz : ‖z - (a:ℂ)‖ < r) (h₁ : (P z).re < b)
    (ht : Tendsto (rate κ z) atTop (𝓝 b)) (hz : ∀ᶠ L : ℝ in atTop, κ.Z L z ≠ 0)
    (hd : 0 < δ) (hu : ∀ᶠ L : ℝ in atTop, ∀ w : ℂ, ‖w‖ ≤ r → |w.im| < δ →
      κ.Z L (a+w) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, zerosAtLeast (κ.Z L) (upperSlice a r δ) (c*L) := by
  have hr₀ := (norm_nonneg _).trans_lt hwz
  have hR := hr₀.trans hr
  have ha₀ := hR.trans ha
  by_contra hneg
  have hex (j : ℕ) : ∃ L : ℝ, (j:ℝ) ≤ L ∧ 0 < L ∧ κ.Z L z ≠ 0 ∧
      1 ≤ ‖κ.Z L a‖ ∧
      (∀ w : ℂ, ‖w‖ ≤ r → |w.im| < δ → κ.Z L (a+w) ≠ 0) ∧
      ¬ zerosAtLeast (κ.Z L) (upperSlice a r δ) ((1/((j:ℝ)+1)/2)*L) := by
    have ho : ∃ᶠ L : ℝ in atTop,
        ¬ zerosAtLeast (κ.Z L) (upperSlice a r δ) ((1/((j:ℝ)+1)/2)*L) := by
      intro he
      exact hneg ⟨1/((j:ℝ)+1)/2,by positivity,he.mono fun _ h' => not_not.mp h'⟩
    obtain ⟨L,hn,hj,hL,hz',hm,hu'⟩ := (ho.and_eventually
      ((eventually_ge_atTop (j:ℝ)).and ((eventually_gt_atTop 0).and (hz.and
        ((size_centre hl ha hP hR).and hu))))).exists
    exact ⟨L,hj,hL,hz',hm,hu',hn⟩
  choose L hj hL hzn hm hU hK using hex
  have hlt : Tendsto L atTop atTop :=
    tendsto_atTop_mono hj tendsto_natCast_atTop_atTop
  let F := fun j => centred (κ.Z (L j)) a
  have hn (j : ℕ) : κ.Z (L j) a ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le zero_lt_one (hm _)))
  let S := fun j => (removable hf hr₀ ha₀ (hL j) (hm j)).some
  have hk : Tendsto (fun j => ((S j).k:ℝ) / L j) atTop (𝓝 0) := by
    apply squeeze_zero (fun j => div_nonneg (Nat.cast_nonneg _) (hL j).le) _
      tendsto_one_div_add_atTop_nhds_zero_nat
    intro j
    rw [div_le_iff₀ (hL _)]
    by_contra! hs
    have he := half_count (reflectZ κ _) (hn j) (S j) (hU j)
    apply hK j
    obtain ⟨k,hk',hf'⟩ := he
    exact ⟨k,by linarith only [hk',hs],hf'⟩
  have hfr (j : ℕ) (w : ℂ) (hw : ‖w‖ < min δ r) : F j w ≠ 0 :=
    div_ne_zero (hU j _ (le_of_lt (lt_min_iff.mp hw).2)
      (w.abs_im_le_norm.trans_lt (lt_min_iff.mp hw).1)) (hn j)
  refine no_sparse (F := F) (L := L) (C := a+3*r) (b := b-(P a).re)
    (lt_min hd hr₀) (by positivity) hL (fun j => reflectCentred κ a (L j)) hfr
    (reference_analytic hr hA) (fun x hx => ?_) hwz ?_ ?_ ?_ S hk
  · obtain ⟨hx',hx''⟩ := diameter_rate hl ha hP hr x hx
    exact ⟨hx',hx''.comp hlt⟩
  · rw [reference,add_sub_cancel,Complex.sub_re]
    exact sub_lt_sub_right h₁ _
  · intro j
    unfold F centred
    rw [add_sub_cancel]
    exact div_ne_zero (hzn j) (hn j)
  · exact (simple_rate hl ha hP hR hz ht).comp hlt

/-- A pole strictly ahead of the analytic real branch forces a positive
density of nonreal zeros in the same disk. -/
theorem competitorZeros {s : ℂ} {M : ℝ}
    (he : 0 < ε) (ha : r < a) (he' : r < ε * (a-r)) (hM : M < a-r)
    (h₀ : realRoot κ a r P) (hA : AnalyticOnNhd ℂ P (ball (a:ℂ) r))
    (hz : z ∈ ball (a:ℂ) r) (hs : κ.H z s = 0) (hb : (P z).re < s.re) :
    ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, M < z.re ∧ 0 < z.im ∧ z.im < ε * z.re) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, zerosAtLeast (κ.Z L) K (c*L) := by
  obtain ⟨hf,hl⟩ := law_laplace κ
  have hr := pos_of_mem_ball hz
  obtain ⟨w,hw',u,hu,hm⟩ := choose_leader isOpen_ball hA hz hs hb
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h,mem_ball,dist_zero_left,Complex.norm_of_nonneg (hr.trans ha).le] at hw'
    exact ha.not_ge hw'.le
  obtain ⟨ht,_,hd,hf'⟩ := dominant hl hw₀ hu
  rw [mem_ball,dist_eq_norm] at hw'
  obtain ⟨R,hR,hR'⟩ := exists_between hw'
  obtain ⟨δ,hδ,hg⟩ := strip hl ha h₀ hR'
  have heR := hR'.trans (he'.trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hR'.le a) he.le))
  refine ⟨upperSlice a R δ,compact_slice a R δ,fun z hz' => ⟨?_,slice_sector hδ he heR z hz'⟩,
    counts hf hl ha h₀ hA hR' hR hm ht
      (hf'.mono fun _ ht' => ht' _ (mem_ball_self hd)) hδ hg⟩
  have h₁ := (z-(a:ℂ)).abs_re_le_norm.trans hz'.1
  rw [Complex.sub_re,Complex.ofReal_re] at h₁
  linarith only [hM,hR',(abs_le.mp h₁).1]

end
end MayerRatios.Barrier
