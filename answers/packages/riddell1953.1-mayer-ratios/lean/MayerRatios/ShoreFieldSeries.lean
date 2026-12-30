module

public import MayerRatios.ShoreFieldInsert
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

namespace MayerRatios.Shore.Fields

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f v g h : Space d → ℝ}

lemma inserted_bound (hf : Repulsive f) (hv : Field v) (hg : Field g) (hh : Field h)
    (hle : v ≤ g) (n : ℕ) (x : Space d) :
    ‖h x * coeff f (blocked f v x) n‖ ≤ h x * coeff f g n := by
  have ha := blocked_field hf hv x
  rw [Real.norm_of_nonneg (mul_nonneg (hh.nonneg _) (coeff_range hf ha n).1)]
  exact mul_le_mul_of_nonneg_left (coeff_mono hf ha hg ((blocked_le hf hv x).trans hle) n)
    (hh.nonneg _)

lemma inserted_sum (hf : Repulsive f) (hv : Field v) (hh : Field h) :
    HasSum (inserted f v h) (response f v h) := by
  refine hasSum_integral_of_dominated_convergence
    (F := fun n x => h x * coeff f (blocked f v x) n)
    (fun n x => h x * coeff f v n)
    (fun n => (hh.meas.mul (coeff_meas hf (blocked_family hf hv.meas) n)).aestronglyMeasurable)
    (fun n => .of_forall (inserted_bound hf hv hv hh le_rfl n))
    (.of_forall fun x => ((coeff_sum hf hv).mul_left (h x)).summable) ?_
    (.of_forall fun x => (coeff_sum hf (blocked_field hf hv x)).mul_left (h x))
  simp only [tsum_mul_left]
  exact hh.int.mul_const _

/-- The empty configuration contributes a constant along the path. -/
def slope (f v h : Space d → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => inserted f v h n

lemma slope_sum (hf : Repulsive f) (hv : Field v) (hh : Field h) :
    HasSum (slope f v h) (response f v h) := by
  have he := (hasSum_nat_add_iff (f := slope f v h) 1).mp (inserted_sum hf hv hh)
  simpa only [sum_range_one,slope,add_zero] using he

def majorant (f v h : Space d → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (∫ x, h x) * coeff f v n

lemma majorant_sum (hf : Repulsive f) (hv : Field v) (h : Space d → ℝ) :
    Summable (majorant f v h) :=
  (summable_nat_add_iff 1).mp ((coeff_sum hf hv).summable.mul_left _)

lemma slope_bound (hf : Repulsive f) (hv : Field v) (hg : Field g) (hh : Field h)
    (hle : v ≤ g) (n : ℕ) : ‖slope f v h n‖ ≤ majorant f g h n := by
  cases n with
  | zero => simp [slope,majorant]
  | succ n =>
    rw [slope,inserted,majorant,← integral_mul_const]
    exact norm_integral_le_of_norm_le (hh.int.mul_const _)
      (.of_forall (inserted_bound hf hv hg hh hle n))

lemma labelled_derivative (hf : Repulsive f) (hv : Field v) (hh : Field h)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    HasDerivAt (fun s => coeff f (line v h s) n) (slope f (line v h t) h n) t := by
  cases n with
  | zero =>
    simp only [coeff_zero,slope]
    exact hasDerivAt_const t _
  | succ n => exact coeff_derivative hf hv hh ht n

/-- The ideal field at the upper endpoint dominates the series on a bounded segment. -/
lemma segment_cont (hf : Repulsive f) (hv : Field v) (hh : Field h)
    {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (fun t => part f (line v h t)) (Set.Icc 0 b) := by
  have hg := line_field hv hh hb
  refine continuousOn_tsum (f := fun n t => coeff f (line v h t) n)
    (fun n t ht => (labelled_derivative hf hv hh ht.1 n).continuousAt.continuousWithinAt)
    (coeff_sum hf hg).summable (fun n t ht => ?_)
  have ht' := line_field hv hh ht.1
  rw [Real.norm_of_nonneg (coeff_range hf ht' n).1]
  exact coeff_mono hf ht' hg (line_mono v hh ht.2) n

lemma path_derivative (hf : Repulsive f) (hv : Field v) (hh : Field h) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => part f (line v h s)) (response f (line v h t) h) t := by
  have hg := line_field hv hh (show 0 ≤ t+1 by positivity)
  have h₀ := line_field hv hh ht.le
  have hi : t ∈ Set.Ioo (0:ℝ) (t+1) := ⟨ht,by linarith⟩
  rw [← (slope_sum hf h₀ hh).tsum_eq]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n s => coeff f (line v h s) n)
    (g' := fun n s => slope f (line v h s) h n) (majorant_sum hf hg h)
    isOpen_Ioo isPreconnected_Ioo (fun n s hs => labelled_derivative hf hv hh hs.1.le n)
    (fun n s hs => ?_) hi (coeff_sum hf h₀).summable hi
  exact slope_bound hf (line_field hv hh hs.1.le) hg hh (line_mono v hh hs.2.le) n

end
end MayerRatios.Shore.Fields
