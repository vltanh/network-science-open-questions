module

public import Entrance.ForwardIntervals

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace Entrance

namespace Forward

variable {f : ℝ → ℝ} {s r : ℝ} {i : ℕ}

lemma separated_limit (hf : RegularPath f) (hs : 0 < s) {δ : ℕ → ℝ}
    (hm : Tendsto δ atTop (𝓝 0)) (he : ∀ᶠ n in atTop, ∃ w : Times i, separated f s (δ n) w) :
    ∃ a b : Fin i → ℝ, Function.Injective a ∧ ∀ j, Excursion f (a j) (b j) ∧ s ≤ b j - a j := by
  obtain ⟨C,_,hC⟩ := segment_bound hf hs
  let p := fun n => Classical.epsilon (fun w : Times i => separated f s (δ n) w)
  have hp : ∀ᶠ n in atTop, separated f s (δ n) (p n) :=
    he.mono fun _ hn => Classical.epsilon_spec hn
  let K := Set.Icc (0 : Times i) (fun _ => C,fun _ => C)
  have hK : ∀ᶠ n in atTop, p n ∈ K := by
    filter_upwards [hp,hm.eventually_lt_const zero_lt_one] with n hn hi
    have hb (j) := hC _ _ _ hi.le (hn.1 j)
    have hab (j) : (p n).1 j ≤ (p n).2 j := by linarith [(hn.1 j).length]
    exact ⟨⟨fun j => (hn.1 j).start,fun j => (hn.1 j).start.trans (hab j)⟩,
      ⟨fun j => (hab j).trans (hb j),hb⟩⟩
  have hc : IsCompact K := isCompact_Icc
  obtain ⟨w,_,φ,hφ,hw⟩ := hc.tendsto_subseq' hK.frequently
  have hx (j) := tendsto_pi_nhds.mp hw.fst_nhds j
  have hy (j) := tendsto_pi_nhds.mp hw.snd_nhds j
  have h' := hφ.tendsto_atTop.eventually hp
  refine ⟨w.1,w.2,?_,fun j => segment_limit hf hs (hm.comp hφ.tendsto_atTop)
    (hx j) (hy j) (h'.mono fun _ hi => hi.1 j)⟩
  intro j l heq
  by_contra hjl
  have hl : s ≤ |w.1 j - w.1 l| :=
    ge_of_tendsto ((hx j).sub (hx l)).abs (h'.mono fun _ hi => hi.2 j l hjl)
  rw [heq,sub_self,abs_zero] at hl
  exact (not_le.mpr hs) hl

lemma excursions_of_rank (hf : RegularPath f) {T : ℕ → ℝ} {k : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hm : Tendsto (fun n => T n / k n) atTop (𝓝 0))
    {z : MassSpace} (hz : Tendsto (fun n => sample (T n) (k n) (passage f)) atTop (𝓝 z))
    (hr : 0 < r) (h : r < z i) :
    ∃ a b : Fin (i+1) → ℝ, Function.Injective a ∧
      ∀ j, Excursion f (a j) (b j) ∧ r < b j - a j := by
  obtain ⟨s,hrs,hs⟩ := exists_between h
  have he : ∀ᶠ n in atTop, ∃ w : Times (i+1), separated f s (T n / k n) w := by
    filter_upwards [hT.eventually (eventually_gt_atTop 0),
      (sample_rank_limit hz i).eventually_const_lt hs] with n hu h'
    exact large_increments hf (hr.trans hrs) hu h'
  obtain ⟨a,b,ha,hb⟩ := separated_limit hf (hr.trans hrs) hm he
  exact ⟨a,b,ha,fun j => ⟨(hb j).1,hrs.trans_le (hb j).2⟩⟩

end Forward

end Entrance
