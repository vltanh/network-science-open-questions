module

public import ReceiverTest.GoodEnergy

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

namespace Concentration

open Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C d : ℝ} {μ : Measure (Row n)}

namespace Setting

variable (H : Setting x b c C d μ)
include H

lemma radius_pos : 0 < radius n d := by
  have hl := H.log_pos
  have hd := H.dpos
  unfold radius
  positivity

lemma linear_threshold : d * Real.log n ^ 2 ≤ d^2 * (radius n d)^2 := by
  calc
    _ ≤ d * (Real.log n ^ 2)^2 :=
      mul_le_mul_of_nonneg_left
        (le_self_pow₀ (one_le_pow₀ H.log_one) (by decide : 2 ≠ 0)) H.dpos.le
    _ = _ := by
      rw [radius, div_pow, Real.sq_sqrt H.dpos.le]
      have hd := H.dpos
      field_simp

lemma mean_threshold :
    (d/n) * (Real.sqrt n * d * radius n d) ≤ d^2 * (radius n d)^2 := by
  have hn := H.npos
  have hd := H.dpos
  have hC := H.Cpos
  have hlog := H.log_pos
  have hl : Real.sqrt C ≤ Real.log n ^ 2 := by
    have he : Real.sqrt C ≤ C := Real.sqrt_le_self_iff.mpr (.inr H.params.2.1)
    exact he.trans ((H.scale_C.trans (by linarith only [H.large])).trans
      (le_self_pow₀ H.log_one (by decide : 2 ≠ 0)))
  have hd' : d ≤ C*n := (div_le_iff₀ hn).mp H.params.2.2.2.1
  have hh : Real.sqrt d ≤ Real.log n ^ 2 * Real.sqrt n := by
    apply (Real.sqrt_le_sqrt hd').trans
    rw [Real.sqrt_mul hC.le]
    exact mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _)
  have hs : Real.sqrt n / n ≤ radius n d := by
    rw [radius, div_le_div_iff₀ hn (Real.sqrt_pos.mpr hd)]
    apply (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq
    rw [mul_left_comm, Real.mul_self_sqrt hn.le]
  calc
    _ = d^2 * radius n d * (Real.sqrt n / n) := by ring
    _ ≤ d^2 * radius n d * radius n d :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg _) H.radius_pos.le)
    _ = _ := by ring

lemma row_scale (i : Fin n) :
    ‖design x b (rowEffect i)‖^2 ≤ scale c C * (n*x i / Real.sqrt d)^2 := by
  have hd := H.dpos
  have hn := H.npos
  have hx := H.params.pos i
  have hf := (div_le_iff₀ H.cpos).mp H.scale_row
  have hs := zero_lt_one.trans_le H.scale_one
  apply (H.row_norm i).trans
  rw [div_pow, Real.sq_sqrt hd.le, ← mul_div_assoc, le_div_iff₀ hd]
  calc
    _ = (factor C * d) * (n*x i) := by ring
    _ ≤ (scale c C * c * d) * (n*x i) := by gcongr
    _ = (scale c C * (c*d)) * (n*x i) := by ring
    _ ≤ (scale c C * (n*x i)) * (n*x i) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (H.odds_lower i) hs.le) (by positivity)
    _ = _ := by ring

variable [IsProbabilityMeasure μ]

lemma row_event (i : Fin n) :
    Likely μ (cost n) (fun ω => |∑ j, centeredArc x b ω.1 i j| ≤ n*x i * radius n d) := by
  have ht : 0 < n*x i / Real.sqrt d :=
    div_pos (mul_pos H.npos (H.params.pos i)) (Real.sqrt_pos.mpr H.dpos)
  apply (H.direction (v := design x b (rowEffect i)) ⟨_,rfl⟩ ht (H.row_scale i)).mono
  intro ω hω
  rw [H.dot_eq, row_dot] at hω
  exact hω.trans_eq (by unfold radius; ring)

lemma col_event (j : Fin n) :
    Likely μ (cost n) (fun ω => |inSum (centeredArc x b ω.1) j| ≤ d * radius n d) := by
  have hd := H.dpos
  have hs := Real.sqrt_pos.mpr hd
  have he : ‖design x b (colEffect j)‖^2 ≤ scale c C * (Real.sqrt d)^2 := by
    rw [Real.sq_sqrt hd.le]
    exact (H.col_norm j).trans (mul_le_mul_of_nonneg_right H.scale_factor hd.le)
  apply (H.direction (v := design x b (colEffect j)) ⟨_,rfl⟩ hs he).mono
  intro ω hω
  rw [H.dot_eq, col_dot] at hω
  apply hω.trans_eq
  rw [radius]
  field_simp
  rw [Real.sq_sqrt hd.le, mul_comm]

lemma total_event :
    Likely μ (cost n) (fun ω => |total (centeredArc x b ω.1)| ≤ Real.sqrt n * d * radius n d) := by
  have hd := H.dpos
  have hn := H.npos
  have hs : 0 < Real.sqrt n * Real.sqrt d := by positivity
  have he : ‖design x b (wholeEffect n)‖^2 ≤ scale c C * (Real.sqrt n * Real.sqrt d)^2 := by
    rw [mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hn.le]
    exact (H.whole_norm).trans (mul_le_mul_of_nonneg_right H.scale_factor (by positivity))
  apply (H.direction (v := design x b (wholeEffect n)) ⟨_,rfl⟩ hs he).mono
  intro ω hω
  rw [H.dot_eq, whole_dot] at hω
  apply hω.trans_eq
  rw [radius]
  field_simp
  rw [Real.sq_sqrt hd.le, mul_comm]

lemma weighted_event :
    Likely μ (cost n) (fun ω =>
      |∑ j, x j * inSum (centeredArc x b ω.1) j| ≤ d^2 * (radius n d)^2) := by
  have he := H.weighted_norm.trans (mul_le_mul_of_nonneg_right H.scale_weight (sq_nonneg d))
  apply (H.direction (v := design x b (weightedEffect x)) ⟨_,rfl⟩ H.dpos he).mono
  intro ω hω
  rw [H.dot_eq, weighted_dot] at hω
  exact hω.trans H.linear_threshold

lemma margin_event :
    Likely μ ((n:ℝ)*cost n + n*cost n + cost n)
      (fun ω => MarginsOK x (centeredArc x b ω.1) d (radius n d)) := by
  have hr := Likely.all H.row_event
  have hc := Likely.all H.col_event
  rw [Fintype.card_fin] at hr hc
  exact ((hr.add hc).add H.total_event).mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩

end Setting

end Concentration
end Dense
end ReceiverTest
