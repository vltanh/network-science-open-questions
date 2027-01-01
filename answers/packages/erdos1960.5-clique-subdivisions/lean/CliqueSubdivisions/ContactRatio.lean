module

public import CliqueSubdivisions.ContactBucket
public import CliqueSubdivisions.PivotScales
public import CliqueSubdivisions.ForestTight

@[expose] public section

namespace CliqueSubdivisions.Contact

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Cyclic Simplicity

variable {n : ℕ} {S T : EdgeSet n} {C : Finset (Fin n)} {x y u v : Fin n}

open Forest

variable {z η ε : ℝ}

lemma same_cyc (hT : T ∈ bucket S) : cyc T = cyc S := by
  ext v
  rw [cyc_iff,cyc_iff,same_cluster hT]
  exact (show core (host T) = core (host S) from same_verts hT) ▸ Iff.rfl

def largeFraction (ε : ℝ) (S : EdgeSet n) :=
  ε*(cyc S).card < (badContact S).card

lemma threshold_sum (S : EdgeSet n) (ε : ℝ) :
    ε*(cyc S).card * Arms.mass (bucket S) (largeFraction ε) ≤
      ∑ T ∈ bucket S, ((badContact T).card:ℝ) := by
  rw [Arms.mass,mul_comm,← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (g := fun T => ((badContact T).card:ℝ)) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
  intro T hT
  obtain ⟨h,hT'⟩ := mem_filter.mp hT
  rw [← same_cyc h]
  exact hT'.le

lemma bucket_fraction (hn : 0 < n) (hz : Small z) (hη : η ≤ 1/24)
    (hε : 0 < ε) (hp : nearProfile (coreSize S) (coreSurplus S) n z η) :
    Arms.mass (bucket S) (largeFraction ε) / (bucket S).card ≤ 8*z/ε := by
  obtain ⟨hs,_,_,hu⟩ := Pivot.raw_scales hz hη hp
  have hz' := hz.pos
  have hs' : (0:ℝ) < coreSize S := lt_of_lt_of_le (by positivity) hs
  have hc : (0:ℝ) < (cyc S).card := hs'.trans_le
    (Nat.cast_le.mpr (card_le_card (core_sub S)))
  have hratio : (coreSurplus S:ℝ) ≤ 8*z*coreSize S := by
    exact hu.trans (by linarith only [mul_le_mul_of_nonneg_left hs hz'.le])
  have hb : (coreSize S : ℝ) * (∑ T ∈ bucket S, ((badContact T).card:ℝ)) ≤
      (bucket S).card * (coreSurplus S:ℝ) * (cyc S).card := by
    exact_mod_cast bad_contact_bucket S
  have he := (mul_le_mul_of_nonneg_left (threshold_sum S ε) hs'.le).trans hb
  apply (div_le_div_iff₀ (bucket_pos S) hε).mpr
  apply le_of_mul_le_mul_left _ (mul_pos hs' hc)
  have hk := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg (α := ℝ) (bucket S).card)) hc.le
  linarith only [he,hk]

theorem finite_bad (hn : 0 < n) (hz : Small z) (hη : η ≤ 1/24) (hε : 0 < ε)
    (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hcard : ∀ S T, S.card = T.card → w S = w T) :
    prob w (largeFraction ε) ≤
      8*z/ε + prob w (fun S => ¬ nearProfile (coreSize S) (coreSurplus S) n z η) := by
  have hz' := hz.pos
  have h := mixture_le hw (fun S => ¬ nearProfile (coreSize S) (coreSurplus S) n z η)
    (fun S => Arms.mass (bucket S) (largeFraction ε) / (bucket S).card)
    (fun _ => 8*z/ε)
    (fun S => (div_le_one (bucket_pos S)).mpr (Arms.mass_le _ _)) (fun _ => by positivity)
    (fun _ hs => bucket_fraction hn hz hη hε (not_not.mp hs))
  rw [← sum_mul,hw₁,one_mul,← Arms.average_mass hcard] at h
  exact h

lemma weight_nonneg (hn : 0 < n) (hz : 0 < z) :
    ∀ S : EdgeSet n, 0 ≤ independent (probAt n z) S := by
  rw [prob_at hn hz]
  have hp := parameter_pos hz
  apply independent_nonneg (by positivity)
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)

lemma relative (ζ : ℕ → ℝ) (hζ : ∀ᶠ n in atTop, 0 < ζ n)
    (hz : Tendsto ζ atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / Real.log n) atTop atTop)
    (hε : 0 < ε) :
    Tendsto (fun n => prob (independent (probAt n (ζ n))) (largeFraction (n := n) ε))
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop 0,hζ] with n hn hz'
    exact hb.trans_le (prob_nonneg (weight_nonneg hn hz') _)
  intro b hb
  obtain ⟨C,_,hC⟩ := concentration hζ hz hg (b/2) (half_pos hb)
  have hη := (Real.tendsto_sqrt_atTop.comp (grows hg)).const_div_atTop C
  have hk := (hz.const_mul 8).div_const ε
  rw [mul_zero,zero_div] at hk
  filter_upwards [eventually_gt_atTop 0,hζ,hC,
    hz.eventually_le_const (show (0:ℝ) < 1/10000 by norm_num),
    hη.eventually_le_const (show (0:ℝ) < 1/24 by norm_num),
    hk.eventually_lt_const (half_pos hb)] with n hn hp he hs hh hm
  apply lt_of_le_of_lt (finite_bad hn ⟨hp,hs⟩ hh hε _
    (weight_nonneg hn hp) (independent_sum _ _) ?_)
  · exact (add_lt_add_of_lt_of_le hm he).trans_eq (add_halves _)
  · intro S T h
    simp only [independent,h]

end

end CliqueSubdivisions.Contact
