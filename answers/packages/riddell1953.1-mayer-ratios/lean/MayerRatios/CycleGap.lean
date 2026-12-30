module

public import MayerRatios.Range
public import MayerRatios.CycleUpper
public import MayerRatios.CycleLower

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Test MayerRatios.Tree ShiftRoot Variation LastStep Away

namespace TreeBound

variable {d k : ℕ} {f : Space d → ℝ}

/-- A hit at the marked site and at any other site counts at least twice. -/
lemma charged (hf : Repulsive f) (x : Fin k → Space d) :
    (∫ b, hit f (fun _ => 1) (translate x b)) + penalty f f x ≤
      (k+1:ℝ) * mass f := by
  have hi := (hit_int hf unit_gate x).1
  have hs (j : Option (Fin k)) := hf.integrable.comp_add_left (pinned x j)
  have hc : Integrable (fun b => f b * (1 - background f b x)) volume := by
    simpa only [mul_sub,mul_one] using!
      (hf.integrable.sub (weighted_background_int hf hf x))
  rw [penalty,← integral_add hi hc]
  refine (integral_mono (hi.add hc) (integrable_finsetSum univ (fun j _ => hs j))
    (fun b => ?_)).trans ?_
  · simp only [Pi.add_apply,hit,Fintype.prod_option,Fintype.sum_option,
      mul_one,translate,pinned,Option.elim_none,Option.elim_some,zero_add]
    have hx := union_bound hf x b
    unfold background at *
    linarith
  rw [integral_finsetSum _ fun j _ => hs j]
  simp [integral_add_left_eq_self,mass]

lemma saving (hf : Repulsive f) :
    energy f ≤ 6 * mass f^3 * Strict.deficit (rooted f) (Test.rate f (fun _ => 1)) 2 := by
  let c := mass f ^ (2+1) * (2:ℕ).factorial
  let A := transMass (ι := Fin 2) f (fun _ => 1)
  let L := Test.rate f (fun _ => 1)
  let B := fun x : Fin 2 → Space d => kernel f (fun _ => 1) x * ((2+1:ℝ)*mass f)
  have hm : 0 < mass f := hf.pos
  have hp : 0 < c := by unfold c; positivity
  obtain ⟨ha,ea⟩ := integral_block (Fin 2) hf unit_gate
  have hb := (kernel_integral (Fin 2) hf unit_gate).1.mul_const ((2+1:ℝ)*mass f)
  have he : (∫ x, B x) = (2+1:ℝ)*rooted f 2 * c := by
    unfold B c
    simp only [integral_mul_const,norm_kernel (Fin 2) hf unit_gate,gated_one,
      Fintype.card_fin,pow_succ]
    ring
  have he' : (∫ x, A x) = L 2 * c := by
    rw [show L = Test.rate f (fun _ => 1) from rfl, Test.rate,ea]
    exact (div_mul_cancel₀ _ hp.ne').symm
  obtain ⟨hi,heq⟩ := LastStep.normalized hf hf 2
  have hle : (∫ x, A x) +
      (∫ x : Fin 2 → Space d, kernel f (fun _ => 1) x * penalty f f x) ≤ ∫ x, B x := by
    rw [← integral_add (show Integrable A volume from ha) hi]
    apply integral_mono (ha.add hi) hb
    intro x
    simp only [Pi.add_apply,transMass,← mul_add]
    simpa using mul_le_mul_of_nonneg_left (charged hf x) (positive hf unit_gate x)
  have hh := lossLower hf hf (t := 1) zero_le_one (by simp)
  rw [he,he',heq] at hle
  change _ ≤ _ * Strict.deficit (rooted f) L 2
  norm_num [c,Strict.deficit,Nat.factorial] at hh hle ⊢
  linarith

end TreeBound

/-- The triangle and four-cycle contributions force a logarithmic gap. -/
theorem cycleGap {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let T₃ := (∫ z : Space d × Space d,
      f z.1 * f z.2 * f (z.1-z.2) ∂volume.prod volume) / mass f ^ 2
    let T₄ := energy f / mass f ^ 3
    T₃ / (2*Real.exp 1^2) + T₄ / (6*Real.exp 1^3) ≤
      Real.log (Real.exp 1 / growth f) := by
  intro T₃ T₄
  let u := rooted f
  let L := Test.rate f (fun _ => 1)
  have hm : 0 < mass f := hf.pos
  have hp : 0 < growth f := Real.exp_pos _
  have h₁ : T₃/2 = 3/2-u 2 := by
    have h := rooted_two hf
    rw [star_pair_integral hf] at h
    change _ / mass f ^ 2 / 2 = 3/2-rooted f 2
    unfold triangleDensity at h
    linarith
  have h₂ : T₄/6 ≤ Strict.deficit u L 2 := by
    rw [show T₄ = energy f / mass f ^ 3 from rfl,div_div,div_le_iff₀ (by positivity)]
    exact (TreeBound.saving hf).trans_eq (by ring)
  obtain ⟨h₀,hu,_⟩ := initialGrowth hd hf
  have hr : LogRates u L := by
    unfold u L
    rw [← gated_one]
    exact rates hf unit_gate
  have he : Strict.deficit u L 1 = 3/2 - u 2 := by
    change LogRates (rooted f) L at hr
    have hi := hr 0
    have hj := hr 1
    norm_num [convolution,sum_range_succ,h₀,hu,Strict.deficit,u] at hi hj ⊢
    linarith
  calc
    _ = (T₃/2)/Real.exp 1^2 + (T₄/6)/Real.exp 1^3 := by ring
    _ ≤ Strict.saving u L := by
      rw [Strict.saving,he,h₁]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right h₂ (by positivity))
    _ ≤ _ := by
      rw [Strict.saving_formula hr h₀ hu,Real.log_div (Real.exp_pos _).ne' hp.ne',Real.log_exp]
      have h := (Real.log_le_iff_le_exp hp).mpr (strictGrowth hd hf).2.1
      unfold u
      linarith

end
end MayerRatios
