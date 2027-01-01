module

public import CliqueSubdivisions.ExpClockTies

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Arrival.Exponential

open MeasureTheory ProbabilityTheory

variable {ω : Ω} {d : ℕ}

lemma intensity_continuous (d : ℕ) : Continuous (intensity d) := by
  unfold intensity
  fun_prop

lemma intensity_mono (d : ℕ) : Monotone (intensity d) := by
  intro u v huv
  unfold intensity
  gcongr

lemma intensity_strict {s t : ℝ} (hd : d ≠ 0) (ht : 0 < t) (h : s < t) :
    intensity d s < intensity d t := by
  unfold intensity
  apply div_lt_div_of_pos_right _ (by positivity)
  refine pow_lt_pow_left₀ ?_ (by positivity) hd
  exact mul_lt_mul_of_pos_left ((max_lt h ht).trans_le (le_max_left _ _)) (by norm_num)

lemma left_interval {t y : ℝ} (h : y < intensity d t) :
    ∃ s : ℝ, s < t ∧ ∀ u ∈ Set.Ico s t, y < intensity d u := by
  have hh := (intensity_continuous d).continuousAt.eventually_const_lt h
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨t-δ/2,by linarith,?_⟩
  intro u hu
  apply hb
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hδ,hu.1,hu.2]

lemma right_interval {t y : ℝ} (h : intensity d t < y) :
    ∃ s : ℝ, t < s ∧ ∀ u ∈ Set.Ico t s, intensity d u < y := by
  have hh := (intensity_continuous d).continuousAt.eventually_lt_const h
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨t+δ,by linarith,?_⟩
  intro u hu
  apply hb
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hδ,hu.1,hu.2]

lemma simple_path (hd : 4 ≤ d) (hs : StrictMono (fun i => Γ d i ω))
    (hh : ∀ b t, Γ d b ω ≤ intensity d t ↔ b ≤ count d t ω) :
    SimplePath d ω := by
  have hd' : d ≠ 0 := by omega
  have hm : Monotone (fun t => count d t ω) := by
    intro s t hst
    exact (hh _ _).mp (((hh _ s).mpr le_rfl).trans (intensity_mono d hst))
  have hv (t : ℝ) : intensity d t < Γ d (count d t ω + 1) ω :=
    lt_of_not_ge fun h => Nat.not_succ_le_self _ ((hh _ _).mp h)
  have hz (t : ℝ) (ht : t ≤ 0) : intensity d t = 0 := by
    simp [intensity,max_eq_right ht,zero_pow hd']
  have hg (i : ℕ) : 0 < Γ d (i+1) ω :=
    (gamma_zero d ω).symm.trans_lt (hs (Nat.zero_lt_succ i))
  refine ⟨hm,?_,?_,?_⟩
  · intro t
    obtain ⟨s,hts,hu⟩ := right_interval (hv t)
    refine ⟨s,hts,?_⟩
    intro u hut
    apply le_antisymm _ (hm hut.1)
    exact Nat.le_of_not_lt fun h => (hu u hut).not_ge ((hh _ _).mpr h)
  · intro t
    by_cases hj : JumpAt d t ω
    · rw [ite_eq_left hj]
      obtain ⟨k,hk⟩ := hj
      have ht : 0 < t := by
        by_contra! ht
        exact (hg k).ne' (hk.trans (hz t ht))
      have he := count_eq_of_block hs (show ω ∈ block d (intensity d t) (k+1) from
        ⟨hk.le,hk.symm.trans_lt (hs (Nat.lt_succ_self _))⟩)
      obtain ⟨s,hst,hu⟩ := left_interval ((hs (Nat.lt_succ_self k)).trans_eq hk)
      refine ⟨s,hst,?_⟩
      intro u hut
      have hb : ω ∈ block d (intensity d u) k :=
        ⟨(hu u hut).le,(intensity_strict hd' ht hut.2).trans_eq hk.symm⟩
      rw [count_eq_of_block hs hb,he]
    · rw [ite_eq_right hj]
      by_cases h0 : count d t ω = 0
      · refine ⟨t-1,by linarith,?_⟩
        intro u hu
        exact Nat.add_zero _ |>.trans (le_antisymm (hm hu.2.le) (h0.trans_le (Nat.zero_le _)))
      have hl : Γ d (count d t ω) ω < intensity d t := by
        refine lt_of_le_of_ne ((hh _ _).mpr le_rfl) ?_
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hk]
        exact fun he => hj ⟨k,he⟩
      obtain ⟨s,hst,hu⟩ := left_interval hl
      exact ⟨s,hst,fun u hut => le_antisymm (hm hut.2.le) ((hh _ _).mp (hu u hut).le)⟩
  · constructor
    · exact count_eq_of_block hs ⟨by rw [gamma_zero,hz 0 le_rfl],
        (hz 0 le_rfl).trans_lt (hg 0)⟩
    · rintro ⟨i,hi⟩
      exact (hg i).ne' (hi.trans (hz 0 le_rfl))

end CliqueSubdivisions.Arrival.Exponential
