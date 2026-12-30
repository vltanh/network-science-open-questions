module

public import MayerRatios.CycleGap
public import MayerRatios.CayleyLoss
public import MayerRatios.Value

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace TreeBound

variable {d : ℕ → ℕ} {f : (j : ℕ) → Space (d j) → ℝ}

lemma approach (hd : ∀ j, 0 < d j) (hf : ∀ j, Repulsive (f j))
    (h : Tendsto (fun j => energy (f j) / mass (f j) ^ 3) atTop (𝓝 0)) :
    Tendsto (fun j => growth (f j)) atTop (𝓝 (Real.exp 1)) := by
  have hc (n : ℕ) : Tendsto (fun j => rooted (f j) n) atTop (𝓝 (Soft.free n)) := by
    have ht := ((h.sqrt.const_mul ((n:ℝ)^2)).mul_const (Soft.free n)).const_sub (Soft.free n)
    simp only [Real.sqrt_zero,mul_zero,zero_mul,sub_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun j => sub_le_comm.mp (cayleyLoss (hd j) (hf j) n).2)
      (fun j => sub_nonneg.mp (cayleyLoss (hd j) (hf j) n).1)
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · obtain ⟨q,hq,hq'⟩ := exists_between (max_lt hb (Real.exp_pos 1))
    obtain ⟨hbq,hp⟩ := max_lt_iff.mp hq
    obtain ⟨n,hn⟩ := Soft.above_power hp hq'
    filter_upwards [(hc n).eventually (eventually_gt_nhds hn)] with j hj
    exact hbq.trans (lt_of_pow_lt_pow_left₀ n (Real.exp_pos _).le
      (hj.trans_le ((growthBounds (hd j) (hf j)).2.2.1 n).2))
  exact .of_forall fun j => ((growthBounds (hd j) (hf j)).2.1).trans_lt hb

lemma gap (hd : ∀ j, 0 < d j) (hf : ∀ j, Repulsive (f j))
    (h : Tendsto (fun j => (growth (f j))⁻¹) atTop (𝓝 (Real.exp 1)⁻¹)) :
    Tendsto (fun j => energy (f j) / mass (f j) ^ 3) atTop (𝓝 0) := by
  have ht := ((h.const_mul (Real.exp 1)).log (by positivity)).mul_const (6*Real.exp 1^3)
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne',Real.log_one,zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun j => div_nonneg (energyPos (hf j)).le (pow_nonneg (hf j).pos.le _)) ?_
  intro j
  have hu := cycleGap (hd j) (hf j)
  dsimp only at hu ⊢
  rw [← div_eq_mul_inv,← div_le_iff₀ (by positivity : 0 < 6*Real.exp 1^3)]
  refine (le_add_of_nonneg_left ?_).trans hu
  have ht₃ : 0 ≤ (∫ z : Space (d j) × Space (d j),
      f j z.1 * f j z.2 * f j (z.1-z.2) ∂volume.prod volume) :=
    integral_nonneg fun z => mul_nonneg (mul_nonneg ((hf j).nonneg _) ((hf j).nonneg _))
      ((hf j).nonneg _)
  positivity

end TreeBound

/-- A criterion for approach to the tree endpoint in varying dimension. -/
theorem treeEndpoint {d : ℕ → ℕ} (hd : ∀ j, 0 < d j)
    {f : (j : ℕ) → Space (d j) → ℝ} (hf : ∀ j, Repulsive (f j)) :
    let r := fun j => (growth (f j))⁻¹
    let Q := fun j => edgePressure (rooted (f j)) (r j)
    let T₄ := fun j => energy (f j) / mass (f j) ^ 3
    (Tendsto r atTop (𝓝 (Real.exp 1)⁻¹) ↔ Tendsto T₄ atTop (𝓝 0)) ∧
      (Tendsto Q atTop (𝓝 (1/2)) ↔ Tendsto T₄ atTop (𝓝 0)) := by
  intro r Q T₄
  have he := Real.exp_pos 1
  have hbound (j) := pressureFloor (hd j) (hf j)
  have hr (j) : (Real.exp 1)⁻¹ ≤ r j :=
    (inv_le_inv₀ he (Real.exp_pos _)).mpr (growthBounds (hd j) (hf j)).2.1
  refine ⟨⟨TreeBound.gap hd hf,fun h => (TreeBound.approach hd hf h).inv₀ he.ne'⟩,?_,?_⟩
  · intro h
    have ht := ((h.sub_const (1/2)).const_mul (3/2)).const_add (Real.exp 1)⁻¹
    simp only [sub_self,mul_zero,add_zero] at ht
    apply TreeBound.gap hd hf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hr ?_
    intro j
    change r j ≤ (Real.exp 1)⁻¹ + 3/2 * (Q j - 1/2)
    have hl : 1/2 + 2/3 * (r j - (Real.exp 1)⁻¹) ≤ Q j := hbound j
    linarith
  intro h
  have hg := TreeBound.approach hd hf h
  have ht := ((((hg.div_const (Real.exp 1)).const_sub 1).const_mul 2).sqrt.const_mul 2).const_add (1/2)
  simp only [div_self he.ne',sub_self,mul_zero,Real.sqrt_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun j => ?_)
    (fun j => (pressureCeiling (hd j) (hf j)).2)
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sub_nonneg.mpr (hr j)))).trans
    (hbound j)

end
end MayerRatios
