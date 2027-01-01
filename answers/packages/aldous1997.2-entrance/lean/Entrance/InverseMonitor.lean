module

public import Entrance.InverseQuantize
public import Entrance.InverseInterior
public import Entrance.GridLaw

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

namespace Inverse

open ProfileLaw

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m r k : ℕ} {s u h t : ℝ} {B : Ω → ℝ → ℝ} {A : GraphArray}
  {F : (Fin m → ℝ) → ℝ}

def gate (k : ℕ) (s x : ℝ) := max 0 (min 1 (1 - k*(x-s)))

theorem gate_range (k : ℕ) (s x : ℝ) : 0 ≤ gate k s x ∧ gate k s x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem gate_one (k : ℕ) {x : ℝ} (hx : x ≤ s) : gate k s x = 1 := by
  have ha : (k:ℝ) * (x-s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hx)
  rw [gate,min_eq_left (by linarith : 1 ≤ 1 - k*(x-s)),max_eq_right zero_le_one]

theorem gate_limit {x : ℕ → ℝ} {y w : ℝ} (hx : Tendsto x atTop (𝓝 y))
    (hne : y ≠ s) (hw : w ≤ u ↔ s ≤ y) :
    Tendsto (fun k : ℕ => gate k s (x k)) atTop (𝓝 (bit u w)) := by
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hne with hy | hy
  · filter_upwards [hx.eventually (gt_mem_nhds hy)] with k hk
    rw [gate_one k hk.le,bit,ite_eq_left (lt_of_not_ge (mt hw.mp hy.not_ge))]
  · have hp : Tendsto (fun k : ℕ => (k:ℝ)*(x k-s)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_pos (sub_pos.mpr hy) (hx.sub_const s)
    filter_upwards [hp.eventually (eventually_ge_atTop 1)] with k hk
    rw [gate, max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hk)),bit,
      ite_eq_right (not_lt.mpr (hw.mpr hy.le))]

/-- A continuous reading of sampled path values. Each gate stays open before first passage. -/
def monitor (r : ℕ) (h : ℝ) (k : ℕ) (s : ℝ) (x : ℝ → ℝ) :=
  h * ∑ j ∈ range r, gate k s
    (grid ((k+1)^2) (mesh (time h j) (k+1)) x)

def monitors (r : ℕ) (h : ℝ) (k : ℕ) (s : Fin m → ℝ) (x : ℝ → ℝ) :=
  fun i => monitor r h k (s i) x

theorem monitor_bound (hh : 0 ≤ h) (r k : ℕ) (s : ℝ) (x : ℝ → ℝ) :
    |monitor r h k s x| ≤ r*h := by
  let g j := gate k s (grid ((k+1)^2) (mesh (time h j) (k+1)) x)
  have hl : 0 ≤ ∑ j ∈ range r, g j := sum_nonneg fun _ _ => (gate_range _ _ _).1
  have hu : (∑ j ∈ range r, g j) ≤ (r:ℝ) := by
    refine (sum_le_sum (fun _ _ => (gate_range _ _ _).2)).trans_eq ?_
    simp
  rw [monitor,abs_of_nonneg (mul_nonneg hh hl),mul_comm]
  exact mul_le_mul_of_nonneg_right hu hh

theorem monitor_meas (r : ℕ) (h : ℝ) (k : ℕ) (s : ℝ) :
    Measurable (monitor r h k s) := by
  have hg : Continuous (gate k s) := by unfold gate; fun_prop
  exact measurable_const.mul (Finset.measurable_fun_sum (range r) fun j _ =>
    hg.measurable.comp (ProfileLaw.measurable_grid (X := id) ((k+1)^2)
      (mesh (time h j) (k+1)) fun _ => measurable_pi_apply _))

theorem monitors_meas (r : ℕ) (h : ℝ) (k : ℕ) (s : Fin m → ℝ) :
    Measurable (monitors r h k s) :=
  Measurable.of_eval fun i => monitor_meas r h k (s i)

theorem monitor_int (hh : 0 ≤ h) (r k : ℕ) (s : ℝ) {X : Ω → ℝ → ℝ}
    (hx : Measurable X) :
    Integrable (fun ω => monitor r h k s (X ω)) μ :=
  Integrable.of_bound ((monitor_meas _ _ _ _).comp hx).aestronglyMeasurable (r*h)
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact monitor_bound hh r k s _)

theorem monitor_limit {x : ℝ → ℝ} (hc : Continuous x) (hg : Tendsto x atTop atTop)
    (hh : 0 < h) (r : ℕ) (hn : ∀ j : ℕ, running x (time h j) ≠ s) :
    Tendsto (fun k => monitor r h k s x) atTop (𝓝 (roundDown r h (passage x s))) := by
  unfold monitor roundDown
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro j _
  have hu : 0 < time h j := by unfold time; positivity
  have hx := grid_tendsto (X := fun _ : Unit => x) (ω := ()) hu (running_bdd hc _)
    (fun _ _ => hc.continuousWithinAt)
  exact gate_limit (hx.comp (tendsto_add_atTop_nat 1)) (hn j) (passage_iff hc hg s hu.le)

theorem monitors_limit {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    (hm : Measurable B) (hc : ∀ ω, Continuous (B ω))
    (hb : IsPreBrownianReal (fun u ω => B ω u) μ) (t : ℝ) (hh : 0 < h) (r : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => monitors r h k s (basePath B t ω)) atTop
      (𝓝 (clipped r h (fun i => passage (basePath B t ω) (s i)))) := by
  have hw : ∀ᵐ ω ∂μ, ∀ i j, running (basePath B t ω) (time h j) ≠ s i :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      Wiener.avoids_level (Wiener.pureLaw hm hc hb) (hs i) t (by unfold time; positivity)
  filter_upwards [hw,(regularBase Ω μ B hm hc hb t).1] with ω hω hg
  exact tendsto_pi_nhds.mpr fun i => monitor_limit hg.1.cont hg.1.grows hh r (hω i)

end Inverse

end Forward
end Entrance
