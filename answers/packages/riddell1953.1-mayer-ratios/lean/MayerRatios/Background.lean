module

public import MayerRatios.BackgroundSplit

@[expose] public section

namespace MayerRatios.Away

open Filter Topology MeasureTheory Finset
open Test Graft
open scoped Classical
noncomputable section

open Weighted

variable {d : ℕ} {f : Space d → ℝ}

lemma avoid_rate (hf : Repulsive f) (b : Space d) :
    LogRates (avoid f b) (escape f b) := by
  intro n
  have h : (∫ x : Option (Fin n) → Space d, pinnedKernel f b x) =
      ∑ s : Finset (Fin n), ∫ x, piece f b s x := by
    rw [← integral_finsetSum _ (fun s _ => (piece_integral hf b s).1)]
    exact integral_congr_ae (Eventually.of_forall (factor hf b))
  rw [norm_avoid _ hf,Fintype.card_option,Fintype.card_fin,← powerset_univ,
    sum_powerset,card_univ,Fintype.card_fin,sum_congr rfl (fun k hk =>
      sum_pieces hf b n k (Fintype.card_fin n) (Nat.le_of_lt_succ (mem_range.mp hk))),← mul_sum,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  have hm : 0 < mass f := hf.pos
  apply mul_left_cancel₀ (show mass f ^ (n+1) * (n.factorial:ℝ) ≠ 0 by positivity)
  unfold convolution
  linarith only [h]

lemma avoid_bound (hf : Repulsive f) (b : Space d) (n : ℕ) :
    0 ≤ avoid f b n ∧ avoid f b n ≤ rooted f n := by
  have hm : 0 < mass f := hf.pos
  have h := integral_mono (pinned_kernel_int (Fin n) hf b) (kernel_integral _ hf unit_gate).1
    (fun x => (kernel_range hf b x).2)
  rw [norm_avoid _ hf,norm_kernel _ hf unit_gate,Fintype.card_fin,gated_one] at h
  refine ⟨div_nonneg (integral_nonneg fun x => (kernel_range hf b x).1) (by positivity),?_⟩
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h (by positivity)) (by positivity)

lemma avoid_start (hf : Repulsive f) (b : Space d) : avoid f b 0 = 1 := by
  have h := norm_kernel (Fin 0) hf unit_gate
  simp only [Fintype.card_fin,gated_one,Tree.rooted_base hf] at h
  simpa [avoid,background] using h

private lemma translated_slice (hf : Repulsive f) (b : Space d) (n : ℕ) :
    (∫ x : Fin n → Space d, block f (fun _ => 1) (translate x b)) =
      mass f ^ n * n.factorial * (rooted f n - (1-f b)*avoid f b n) := by
  have he (x : Fin n → Space d) :
      block f (fun _ => 1) (translate x b) =
        kernel f (fun _ => 1) x - (1-f b) * pinnedKernel f b x := by
    have hh : hit f (fun _ => 1) (translate x b) = 1 - (1-f b) * background f b x := by
      simp [hit,Fintype.prod_option,background,translate,pinned]
    rw [block_translated,hh,pinnedKernel]
    ring
  simp_rw [he]
  rw [integral_sub (kernel_integral _ hf unit_gate).1
    ((pinned_kernel_int _ hf b).const_mul _),integral_const_mul,norm_kernel _ hf unit_gate,
    norm_avoid _ hf,Fintype.card_fin,gated_one]
  ring

lemma plain_integral (hf : Repulsive f) (n : ℕ) :
    Integrable (fun b => rooted f n - (1-f b)*avoid f b n) volume ∧
    (∫ b, rooted f n - (1-f b)*avoid f b n) = mass f * plain f n := by
  let m := mass f ^ n * n.factorial
  have hm : 0 < mass f := hf.pos
  have hm' : 0 < m := by unfold m; positivity
  have he := translate_preserves (Fin n) d
  have hi := he.integrable_comp_of_integrable (block_int _ hf unit_gate)
  have h : (fun b => rooted f n - (1-f b)*avoid f b n) =
      (fun b => (∫ x : Fin n → Space d, block f (fun _ => 1) (translate x b)) / m) := by
    funext b
    rw [translated_slice hf]
    exact (mul_div_cancel_left₀ _ hm'.ne').symm
  rw [h]
  refine ⟨hi.integral_prod_right.div_const _,?_⟩
  have e : (∫ b, ∫ x : Fin n → Space d, block f (fun _ => 1) (translate x b)) =
      ∫ y : Option (Fin n) → Space d, block f (fun _ => 1) y := by
    conv_rhs =>
      rw [← he.map_eq,integral_map he.measurable.aemeasurable
        (block_meas hf unit_gate).aestronglyMeasurable]
    exact (integral_prod_symm _ hi).symm
  rw [integral_div,e,plain,Test.rate,pow_succ]
  unfold m
  field_simp

end
end MayerRatios.Away
