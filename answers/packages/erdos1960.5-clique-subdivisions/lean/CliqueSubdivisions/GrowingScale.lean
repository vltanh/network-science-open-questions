module

public import CliqueSubdivisions.GrowingScalePowers

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.GrowingPivot.Bracket

open Pivot Forest Bare

namespace ScaleGrid

lemma window_bound {D : ℕ} {α η ξ : ℝ} (h : Bounds D α)
    (hp : 0 < η) (he : η ≤ 1/1000) (hb : 512*η ≤ ξ) :
    ∀ᶠ n : ℕ in atTop,
      1 - ((1+2/η)*κ)/(n:ℝ)^α ≤ prob uniformOrder (fun π : Ordering n =>
        ∀ m ∈ steps n D (start D α n) (finish D α n),
          AtScale (stepZ n (m.val+1)) ξ (reveal π (m.val+1))) := by
  filter_upwards [mesh_eventually h hp he] with n hn
  have hh := hn.error hb
  rw [prob_not (uniform_sum _)] at hh
  refine le_trans (sub_le_comm.mp hh) (prob_mono uniform_nonneg ?_)
  intro π hπ m hm
  obtain ⟨hl,hu⟩ := stepZ_range hn.count hm
  exact hπ _ hl.le hu

end ScaleGrid

theorem scale_control {D : ℕ} {α ξ : ℝ} (h : Bounds D α) (hξ : 0 < ξ) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ m ∈ steps n D (start D α n) (finish D α n),
        AtScale (stepZ n (m.val+1)) ξ (reveal π (m.val+1)))) atTop (𝓝 1) := by
  let η := min (1/1000) (ξ/512)
  have hp : 0 < η := by unfold η; positivity
  have he : η ≤ 1/1000 := min_le_left _ _
  have hb : 512*η ≤ ξ := by linarith only [show η ≤ ξ/512 from min_le_right _ _]
  have hh := (pow_infty h.pos).const_div_atTop ((1+2/η)*ScaleGrid.κ)
  have hg := tendsto_const_nhds (x := (1:ℝ)) |>.sub hh
  rw [sub_zero] at hg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds
    (ScaleGrid.window_bound h hp he hb)
    (Eventually.of_forall fun n => prob_one uniform_nonneg (uniform_sum _) _)

end CliqueSubdivisions.GrowingPivot.Bracket
