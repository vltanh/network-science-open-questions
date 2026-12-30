module

public import MayerRatios.BarrierDefs
public import MayerRatios.ZerosFactor

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Metric Zeros

/-- A product over the zeros near the centre, normalized to constant term one. -/
structure Removal (F : ℂ → ℂ) (r H : ℝ) where
  k : ℕ
  w : Fin k → ℂ
  G : ℂ → ℂ
  regular : Differentiable ℂ G
  value : G 0 = 1
  eqn : ∀ z, F z = G z * ∏ i, (1+w i*z)
  roots : ∀ i, w i ≠ 0 ∧ ‖-(w i)⁻¹‖ ≤ r
  bound : ∀ z, ‖z‖ < r → G z ≠ 0 ∧ ‖G z‖ ≤ Real.exp H

/-- Successive division in a disk about an arbitrary positive reference activity. -/
lemma remove {F : ℂ → ℂ} {r H : ℝ} (hr : 0 < r)
    (hf : Differentiable ℂ F) (he : F 0 = 1)
    (hb : ∀ z, ‖z‖ ≤ 3*r → ‖F z‖ ≤ Real.exp H) : Nonempty (Removal F r H) := by
  let T := r/2
  let V := H/(6*T)
  have ht : 0 < T := half_pos hr
  have hv : 6*V*T = H := by unfold V; field_simp
  have htr : 2*T = r := by unfold T; ring
  let S := Factor.lengths F V T
  have hn : S.Nonempty := by
    refine ⟨0,fun _ => 1,F,hf,he,fun z => by simp,fun i => Fin.elim0 i,fun z hz => ?_⟩
    rw [pow_zero,div_one,hv]
    exact hb z (by linarith)
  have hu : BddAbove S := by
    refine ⟨⌊H / Real.log 2⌋₊,?_⟩
    rintro k ⟨w,G,_,hG,_,_,hB⟩
    have h := hB 0 (by rw [norm_zero]; positivity)
    rw [hG,norm_one,le_div_iff₀ (by positivity),one_mul,hv] at h
    have hl := Real.log_le_log (by positivity) h
    rw [Real.log_pow,Real.log_exp] at hl
    exact Nat.le_floor ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hl)
  let k := sSup S
  have hk : k ∈ S := Nat.sSup_mem hn hu
  obtain ⟨w,G,hG,h₀,hf',hw,hb'⟩ := hk
  refine ⟨⟨k,w,G,hG,h₀,hf',?_,?_⟩⟩
  · simpa only [htr] using hw
  intro z hz
  constructor
  · intro hZ
    have hh : k+1 ∈ S := Factor.extend hG h₀ hf' hw hb' hZ (by linarith)
    exact Nat.not_succ_le_self _ (le_csSup hu hh)
  · refine (hb' z (by linarith)).trans ?_
    rw [hv]
    exact div_le_self (Real.exp_pos _).le (one_le_pow₀ (by norm_num))

namespace Removal

variable {F : ℂ → ℂ} {r H δ : ℝ} (R : Removal F r H)

lemma vanishes (i : Fin R.k) : F (-(R.w i)⁻¹) = 0 := by
  rw [R.eqn,prod_eq_zero (mem_univ i),mul_zero]
  rw [mul_neg,mul_inv_cancel₀ (R.roots i).1,add_neg_cancel]

lemma near (hd : 0 < δ) (hz : ∀ z, ‖z‖ < δ → F z ≠ 0) (i : Fin R.k) :
    ‖R.w i‖ ≤ δ⁻¹ := by
  have h : δ ≤ ‖-(R.w i)⁻¹‖ := le_of_not_gt fun h => hz _ h (R.vanishes i)
  rw [norm_neg,norm_inv] at h
  exact (le_inv_comm₀ (norm_pos_iff.mpr (R.roots i).1) hd).mpr h

end Removal

end
end MayerRatios.Barrier
