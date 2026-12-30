module

public import MayerRatios.BarrierDensity
public import MayerRatios.BarrierOver

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Metric

/-- Positive linear density of partition zeros in any prescribed narrow sector. -/
theorem highBarrier {h ε : ℝ} (hh : 0 < h) (hw : h ≤ 1) (he : 0 < ε) :
    ∀ᶠ p : ℝ in 𝓝[>] (0:ℝ), Repulsive (barrier h p) ∧
    ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, 0 < z.im ∧ z.im < ε * z.re) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
        zerosAtLeast (gasSum (barrier h p) (Set.Icc 0 (fun _ => L))) K (c*L) := by
  have hpos : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p := self_mem_nhdsWithin
  have hlt : ∀ᶠ p : ℝ in 𝓝[>] 0, p < 1 :=
    (gt_mem_nhds zero_lt_one : ∀ᶠ p : ℝ in 𝓝 0, p < 1).filter_mono nhdsWithin_le_nhds
  filter_upwards [competitor hh hw he,hpos,hlt] with p hP hp hp'
  obtain ⟨a,r,hr,ha,he',P,hA,h₀,z,hz,s,hs,hb⟩ := hP
  obtain ⟨hf,hl⟩ := barrierLaplace hh hw hp hp'.le
  obtain ⟨w,hw',u,hu,hm⟩ := choose_leader hh hp hp'.le isOpen_ball hA hz hs hb
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h,mem_ball,dist_zero_left,Complex.norm_of_nonneg (hr.trans ha).le] at hw'
    exact ha.not_ge hw'.le
  obtain ⟨ht,_,hd,hf'⟩ := dominant hh hw hp hp'.le hl hw₀ hu
  rw [mem_ball,dist_eq_norm] at hw'
  obtain ⟨R,hR,hR'⟩ := exists_between hw'
  obtain ⟨δ,hδ,hg⟩ := strip hh hw hp hp'.le hl ha h₀ hR'
  have heR := hR'.trans (he'.trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hR'.le a) he.le))
  exact ⟨hf,upperSlice a R δ,compact_slice a R δ,slice_sector hδ he heR,
    counts hh hw hp hp'.le hf hl ha h₀ hA hR' hR hm ht
      (hf'.mono fun _ ht' => ht' _ (mem_ball_self hd)) hδ hg⟩

end
end MayerRatios
