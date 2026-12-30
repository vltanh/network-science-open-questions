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

variable {h p r a R b ε : ℝ} {P : ℂ → ℂ} {z : ℂ}

lemma counts {δ : ℝ}
    (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1) (hf : Repulsive (barrier h p))
    (hl : Laplace h p) (ha : R < a) (hP : realRoot h p a R P)
    (hA : AnalyticOnNhd ℂ P (ball (a:ℂ) R)) (hr : r < R)
    (hwz : ‖z - (a:ℂ)‖ < r) (h₁ : (P z).re < b)
    (ht : Tendsto (rate h p z) atTop (𝓝 b)) (hz : ∀ᶠ L : ℝ in atTop, Z h p L z ≠ 0)
    (hd : 0 < δ) (hu : ∀ᶠ L : ℝ in atTop, ∀ w : ℂ, ‖w‖ ≤ r → |w.im| < δ →
      Z h p L (a+w) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, zerosAtLeast (Z h p L) (upperSlice a r δ) (c*L) := by
  have hr₀ := (norm_nonneg _).trans_lt hwz
  have hR := hr₀.trans hr
  have ha₀ := hR.trans ha
  by_contra hneg
  have hex (j : ℕ) : ∃ L : ℝ, (j:ℝ) ≤ L ∧ 0 < L ∧ Z h p L z ≠ 0 ∧
      1 ≤ ‖Z h p L a‖ ∧
      (∀ w : ℂ, ‖w‖ ≤ r → |w.im| < δ → Z h p L (a+w) ≠ 0) ∧
      ¬ zerosAtLeast (Z h p L) (upperSlice a r δ) ((1/((j:ℝ)+1)/2)*L) := by
    have ho : ∃ᶠ L : ℝ in atTop,
        ¬ zerosAtLeast (Z h p L) (upperSlice a r δ) ((1/((j:ℝ)+1)/2)*L) := by
      intro he
      exact hneg ⟨1/((j:ℝ)+1)/2,by positivity,he.mono fun _ h' => not_not.mp h'⟩
    obtain ⟨L,hn,hj,hL,hz',hm,hu'⟩ := (ho.and_eventually
      ((eventually_ge_atTop (j:ℝ)).and ((eventually_gt_atTop 0).and (hz.and
        ((size_centre hh hw hp hp' hl ha hP hR).and hu))))).exists
    exact ⟨L,hj,hL,hz',hm,hu',hn⟩
  choose L hj hL hzn hm hU hK using hex
  have hlt : Tendsto L atTop atTop :=
    tendsto_atTop_mono hj tendsto_natCast_atTop_atTop
  let F := fun j => centred (Z h p (L j)) a
  have hn (j : ℕ) : Z h p (L j) a ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le zero_lt_one (hm _)))
  let S := fun j => (removable hf hr₀ ha₀ (hL j) (hm j)).some
  have hk : Tendsto (fun j => ((S j).k:ℝ) / L j) atTop (𝓝 0) := by
    apply squeeze_zero (fun j => div_nonneg (Nat.cast_nonneg _) (hL j).le) _
      tendsto_one_div_add_atTop_nhds_zero_nat
    intro j
    rw [div_le_iff₀ (hL _)]
    by_contra! hs
    have he := half_count (reflectZ h p _) (hn j) (S j) (hU j)
    apply hK j
    obtain ⟨k,hk',hf'⟩ := he
    exact ⟨k,by linarith only [hk',hs],hf'⟩
  have hfr (j : ℕ) (w : ℂ) (hw : ‖w‖ < min δ r) : F j w ≠ 0 :=
    div_ne_zero (hU j _ (le_of_lt (lt_min_iff.mp hw).2)
      (w.abs_im_le_norm.trans_lt (lt_min_iff.mp hw).1)) (hn j)
  refine no_sparse (F := F) (L := L) (C := a+3*r) (b := b-(P a).re)
    (lt_min hd hr₀) (by positivity) hL (fun j => reflectCentred _ _ _ _) hfr
    (reference_analytic hr hA) (fun x hx => ?_) hwz ?_ ?_ ?_ S hk
  · obtain ⟨hx',hx''⟩ := diameter_rate hh hw hp hp' hl ha hP hr x hx
    exact ⟨hx',hx''.comp hlt⟩
  · rw [reference,add_sub_cancel,Complex.sub_re]
    exact sub_lt_sub_right h₁ _
  · intro j
    unfold F centred
    rw [add_sub_cancel]
    exact div_ne_zero (hzn j) (hn j)
  · exact (simple_rate hh hw hp hp' hl ha hP hR hz ht).comp hlt

end
end MayerRatios.Barrier
