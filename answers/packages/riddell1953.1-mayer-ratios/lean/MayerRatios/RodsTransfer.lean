module

public import MayerRatios.RodsPhase
public import MayerRatios.RodsStep
public import MayerRatios.RodsSlope
public import MayerRatios.RodsIsolate
public import MayerRatios.RodsSeries

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped NNReal ComplexConjugate
open Concave

variable {μ : Measure Axis} [IsFiniteMeasure μ] {τ : Measure ℝ}

lemma wall_order {x y : ℝ} (hx : x ≤ y) (hy : y ≤ x+1) :
    ∀ᶠ m in atTop, cutoff m (some x) ≤ cutoff m (some y) ∧
        cutoff m (some y) ≤ cutoff m (some x) + m + 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-x))]
    with m hm
  have h : 0 ≤ ((m:ℝ)+1)*(x+m) := mul_nonneg (by positivity) (by linarith)
  have h₁ : ((m:ℝ)+1)*(x+m) ≤ ((m:ℝ)+1)*(y+m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h₂ : ((m:ℝ)+1)*(y+m) ≤ ((m:ℝ)+1)*(x+m) + ↑(m+1:ℕ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) m)]
  have hu := Nat.floor_mono h₂
  rw [Nat.floor_add_natCast h] at hu
  exact ⟨Nat.succ_le_succ (Nat.floor_mono h₁),
    (Nat.succ_le_succ hu).trans_eq (by simp [cutoff,point,Nat.add_assoc,Nat.add_comm])⟩

def line (μ : Measure Axis) (τ : Measure ℝ) (m : ℕ) (z : ℂ) :=
  partition μ m (Mesh.weight τ 0 m) (point m) z

lemma gridTurn (ht : Thresholds 1 τ) (hl : LogGaps τ) {m : ℕ} (hm : 0 < m)
    {z : ℂ} (hz : 0 < z.im) :
    (∀ n, line μ τ m z n ≠ 0) ∧
      (∀ i j, i ≤ j → j ≤ i+m+1 → Turn z (line μ τ m z i) (line μ τ m z j)) :=
  positivePhase (Mesh.weight_nonneg τ 0 m) (gridConcave ht hl hm) (gridMass ht hm) (fun _ => measureReal_nonneg) hz
    (gridStep (Mesh.weight_nonneg τ 0 m) (gridMass ht hm) (Approx.point_measurable m) z)

lemma positive_imaginary (ht : Thresholds 1 τ) (hl : LogGaps τ) (s : Option ℝ)
    {z : ℂ} (hz : 0 < z.im) : grand μ τ s z ≠ 0 := by
  apply isolated (w₀ := 0) (F := stepSum μ τ s) (G := grand μ τ s) (U := {w : ℂ | 0 < w.im})
    (power_entire (power_bound ht s)) (by simp [grand_one])
    (isOpen_lt continuous_const Complex.continuous_im) _ (sumLimit ht s) hz
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact ⟨step_entire ht s hm,fun _ h => (gridTurn ht hl hm h).1 _⟩

lemma negative_axis (ht : Thresholds 1 τ) (hl : LogGaps τ) (s : Option ℝ)
    {z : ℂ} (he : grand μ τ s z = 0) : z.im = 0 ∧ z.re < 0 := by
  have hr : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with h|h|h
    · have hc : grand μ τ s (conj z) = conj (grand μ τ s z) := by
        rw [grand,grand,Complex.conj_tsum]
        exact tsum_congr fun n => by simp
      have hp : 0 < (conj z).im := by simpa using h
      exact (positive_imaginary ht hl s hp (hc.trans (by simp [he]))).elim
    · exact h
    exact (positive_imaginary ht hl s h he).elim
  refine ⟨hr,lt_of_not_ge fun hp => ?_⟩
  have h := grand_pos (μ := μ) ht s hr hp
  rw [he,Complex.zero_re] at h
  exact zero_lt_one.not_ge h

end
end MayerRatios.Rods
