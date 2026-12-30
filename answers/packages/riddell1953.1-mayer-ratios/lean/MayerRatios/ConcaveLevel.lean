module

public import MayerRatios.ConcaveDefs

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {n : ℕ} {w d : ℕ → ℝ} {y v : ℝ}

lemma rotate (b : ℝ) (n : ℕ) (y : ℝ) (w : ℕ → ℝ) :
    ∑ i ∈ range n, w i * Real.cos (b-i*y) =
      (wave n w y * Complex.exp ((b:ℂ)*Complex.I)).re := by
  rw [wave,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,← Complex.exp_add]
  simp [Complex.mul_re,Complex.exp_re]
  ring_nf
  tauto

lemma projection (hy : 0 < y) (hp : n*y ≤ Real.pi) {i : ℕ} (hi : i < n) :
    0 < Real.cos (((n:ℝ)-1)*y/2-i*y) := by
  have h : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) i]

def level (n : ℕ) (y : ℝ) (z : ℂ) : Set (ℕ → ℝ) :=
  {w | Weights n w ∧ wave n w y = z}

lemma continuous_wave (n : ℕ) (y : ℝ) : Continuous (fun w => wave n w y) := by
  unfold wave
  fun_prop

lemma closed_weights (n : ℕ) : IsClosed {w | Weights n w} := by
  have he : {w | Weights n w} =
      {w : ℕ → ℝ | ∀ i, 0 ≤ w i} ∩ {w | ∀ i, n ≤ i → w i = 0} ∩
        {w | ∀ i j : ℕ, i ≤ j → w i * w (j+1) ≤ w (i+1) * w j} := by
    ext w
    exact ⟨fun h => ⟨⟨h.pos,h.tail⟩,h.pair⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [he]
  simp only [Set.ofPred_forall]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

/-- Centering the phases makes every projection strictly positive. -/
lemma compact_level (z : ℂ) (hy : 0 < y) (hp : n*y ≤ Real.pi) :
    IsCompact (level n y z) := by
  let b := ((n:ℝ)-1)*y/2
  let u (i : ℕ) := if i < n then ‖z‖ / Real.cos (b-i*y) else 0
  have hc : IsClosed (level n y z) :=
    (closed_weights n).inter (isClosed_eq (continuous_wave n y) continuous_const)
  refine (isCompact_Icc (a := (0 : ℕ → ℝ)) (b := u)).of_isClosed_subset hc ?_
  rintro w ⟨hw,he⟩
  refine ⟨hw.pos,fun i => ?_⟩
  by_cases hi : i < n
  · rw [show u i = _ from ite_eq_left hi,le_div_iff₀ (projection hy hp hi)]
    calc
      _ ≤ ∑ j ∈ range n, w j * Real.cos (b-j*y) :=
        single_le_sum (fun j hj => mul_nonneg (hw.pos j)
          (projection hy hp (mem_range.mp hj)).le) (mem_range.mpr hi)
      _ = _ := rotate _ _ _ _
      _ ≤ _ := Complex.re_le_norm _
      _ = ‖z‖ := by rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  simp [u,hi,hw.tail i (not_lt.mp hi)]

end
end MayerRatios.Concave
