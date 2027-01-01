module

public import CliqueSubdivisions.CyclicAggregate

@[expose] public section

namespace CliqueSubdivisions.Cyclic

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Simplicity Forest

variable {n : ℕ} {w z ε η : ℝ} {ζ : ℕ → ℝ}

lemma decay (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / log n) atTop atTop)
    (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ)^d * exp (-r*(n*ζ n^3))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 1,
    (hg.const_mul_atTop hr).eventually (eventually_ge_atTop ((d:ℝ)+1))] with n hn h
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn'' := zero_lt_one.trans hn'
  rw [← mul_div_assoc,le_div_iff₀ (log_pos hn')] at h
  have he : exp (-r*(n*ζ n^3)) ≤ ((n:ℝ)^(d+1))⁻¹ := by
    rw [← exp_log (show 0 < (n:ℝ)^(d+1) by positivity),← exp_neg,exp_le_exp,log_pow]
    push_cast
    linarith only [h]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)^d)).trans_eq
    (by rw [pow_succ];field_simp)

def loss (n : ℕ) (z ε : ℝ) :=
  144*exp 3 * n^5 * exp (-(ε^2/128)*(n*z^3)) + n * (n * (exp 5 * exp (-(ε/2048)*(n*z^3))))

lemma loss_small (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / log n) atTop atTop)
    (he : 0 < ε) : Tendsto (fun n => loss n (ζ n) ε) atTop (𝓝 0) := by
  have h₁ := (decay hg 5 (show 0 < ε^2/128 by positivity)).const_mul (144*exp 3)
  have h₂ := (decay hg 2 (show 0 < ε/2048 by positivity)).const_mul (exp 5)
  have h := h₁.add h₂
  rw [mul_zero,mul_zero,add_zero] at h
  refine h.congr (fun n => ?_)
  unfold loss
  ring

def bad (z ε : ℝ) (S : EdgeSet n) :=
  ε*(n*z) < |((cyc S).card:ℝ) - n*z| ∨ ∃ v, ε*(n*z) < ((cluster S v).card:ℝ)

lemma bad_bound (hn : 0 < n) (hw : 0 < w) (hz : Small z)
    (hc : parameter z = n*w) (he : 0 < ε) (hε : ε ≤ 1)
    (hζ : z ≤ ε/2048) (hη : η ≤ ε/2048) (hN : 32 ≤ ε*(n*z)) :
    prob (independent (w/(1+w))) (bad (n := n) z ε) ≤
      prob (independent (w/(1+w))) (fun S : EdgeSet n =>
        ¬ nearProfile (coreSize S) (coreSurplus S) n z η) + loss n z ε := by
  let p := independent (n := n.choose 2) (w/(1+w))
  let E (S : EdgeSet n) := ∃ v, ε*(n*z) < ((cluster S v).card:ℝ)
  have hh : prob p (fun S => miss w z ε S ∨ E S) ≤ loss n z ε := by
    refine le_trans ?_ (add_le_add (miss_bound hn hw hz hc he hε)
      (cluster_bound hz hw hc hε hN))
    exact prob_add (weight_pos hw) (fun _ h h' => h.resolve_left h')
  refine le_trans ?_ (add_le_add le_rfl hh)
  apply prob_add (weight_pos hw)
  intro S hs hn'
  exact hs.imp_left fun hv => ⟨accurate_of_near hz hw hc hε hζ hη (not_not.mp hn'),hv⟩

lemma combined (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hz : Tendsto ζ atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / log n) atTop atTop)
    (he : 0 < ε) :
    Tendsto (fun n => prob (independent (probAt n (ζ n))) (bad (n := n) (ζ n) ε))
      atTop (𝓝 0) := by
  let δ := min ε 1
  have hδ : 0 < δ := lt_min he zero_lt_one
  have hδ' : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  have hsmall : ∀ᶠ n in atTop, Small (ζ n) := by
    filter_upwards [hζ,hz.eventually_lt_const (show (0:ℝ) < 1/10000 by norm_num)] with n h h'
    exact ⟨h,h'.le⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hζ,eventually_gt_atTop 0] with n hn hn'
    rw [prob_at hn' hn]
    have := parameter_pos hn
    exact ha.trans_le (prob_nonneg (weight_pos (by positivity)) _)
  intro a ha
  obtain ⟨C,_,hp⟩ := concentration hζ hz hg (a/2) (half_pos ha)
  have hg' := grows hg
  have hη := (tendsto_sqrt_atTop.comp hg').const_div_atTop C
  have hpos : 0 < δ/2048 := by positivity
  filter_upwards [eventually_gt_atTop 0,hsmall,hp,hz.eventually_lt_const hpos,
    hη.eventually_lt_const hpos,(hg'.const_mul_atTop hδ).eventually (eventually_ge_atTop 32),
    (loss_small hg hδ).eventually_lt_const (half_pos ha)] with n hn hs hp' hζ' hη' hN hl
  have hn' : 0 < (n:ℝ) := by positivity
  have hz' := hs.pos
  have h₃ : ζ n ^ 3 ≤ ζ n :=
    pow_le_of_le_one hz'.le (by linarith only [hs.small]) (by decide)
  have hN' := hN.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₃ hn'.le) hδ.le)
  let w := parameter (ζ n)/n
  have hw : 0 < w := div_pos (parameter_pos hz') hn'
  have hc : parameter (ζ n) = n*w := (mul_div_cancel₀ _ hn'.ne').symm
  rw [prob_at hn hz'] at hp' ⊢
  have hu := bad_bound hn hw hs hc hδ hδ' hζ'.le hη'.le hN'
  refine lt_of_le_of_lt ((prob_mono (weight_pos hw) ?_).trans hu) ?_
  · intro S h
    have hh := mul_le_mul_of_nonneg_right hδε (mul_pos hn' hz').le
    rcases h with h|⟨v,h⟩
    · exact Or.inl (hh.trans_lt h)
    exact Or.inr ⟨v,hh.trans_lt h⟩
  exact lt_of_lt_of_eq (add_lt_add_of_le_of_lt hp' hl) (add_halves a)

end

end CliqueSubdivisions.Cyclic
