module

public import MayerRatios.SectorWeakBound

@[expose] public section

namespace MayerRatios.Sector

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Peaks

variable {h : ℝ}

/-- The error bound is uniform on the closed right half-plane. -/
lemma uniform (σ : Laws) (hs : ∀ᵐ t ∂(σ : Measure Interval), 1+2*h ≤ t.val)
    {b : Interval} (hb : b.val = 1+h) (hh : 0 < h) {X : ℝ} (hx : 0 ≤ X)
    {w : ℂ} (hw : 0 ≤ w.re) :
    ‖tilt (law (pair σ b h X)) X w - Barrier.Over.D h w / 2‖ ≤ tiny h X := by
  rw [pair_tilt σ hb]
  exact ratio (at_zero σ h X) (error_bound σ hs hx hw)
    (error_bound σ hs hx (w := 0) le_rfl) (limit_bound hh hw)

end Peaks

/-- Every nonempty weak open set contains a family with a balanced tilt. -/
theorem nearPair {U : Set Laws} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ h : ℝ, 0 < h ∧ h < 1/2 ∧ ∃ μ : ℝ → Laws,
      (∀ᶠ X : ℝ in atTop, μ X ∈ U ∧ 0 < law (μ X) {1}) ∧
      Balanced h (fun X => law (μ X)) := by
  obtain ⟨h,hh,hh',σ,hσ,hs⟩ := Peaks.far ho hu
  let b : Peaks.Interval := ⟨1+h,by constructor <;> linarith⟩
  refine ⟨h,hh,hh',Peaks.pair σ b h,?_,?_⟩
  · exact ((Peaks.pair_limit σ b hh).eventually (ho.mem_nhds hσ)).and
      (Eventually.of_forall fun X => Peaks.atom σ b h X)
  intro C _ δ hδ
  filter_upwards [eventually_ge_atTop 0,(Peaks.tiny_limit hh).eventually_lt_const hδ]
    with X hx hx'
  intro w hw _
  exact (Peaks.uniform σ hs (b := b) rfl hh hx hw).trans_lt hx'

end
end MayerRatios.Sector
