module

public import RankTilt.Tangent
public import RankTilt.Kernel

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

/-- Jensen's bound after an exponential change of law. -/
theorem tilt_jensen {Ω : Type} [Fintype Ω] [Nonempty Ω] (F G : Ω → ℝ) :
    Real.log ((∑ x, Real.exp (F x)) / (Fintype.card Ω : ℝ)) +
        mean F 1 G - mean F 1 F ≤
      Real.log ((∑ x, Real.exp (G x)) / (Fintype.card Ω : ℝ)) := by
  have hp := partition_pos F 1
  have hq := partition_pos G 1
  have hc : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c := Real.log (partition G 1 / partition F 1)
  have hz (x : Ω) : Real.exp (G x - F x - c) =
      tilted G 1 x / tilted F 1 x := by
    unfold c tilted
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by positivity), one_mul, one_mul]
    have : 0 < Real.exp (F x) := Real.exp_pos _
    field_simp
  have hh (x : Ω) : G x - F x - c + 1 ≤ tilted G 1 x / tilted F 1 x :=
    (Real.add_one_le_exp _).trans_eq (hz x)
  have hm' := mean_mono F 1 hh
  have hr : mean F 1 (fun x => tilted G 1 x / tilted F 1 x) = 1 := by
    unfold mean
    apply Eq.trans _ (tilted_sum G 1)
    exact sum_congr rfl fun x _ => mul_div_cancel₀ _ (tilted_pos F 1 x).ne'
  rw [mean_add, mean_sub, mean_sub, mean_const, mean_const, hr] at hm'
  unfold c at hm'
  rw [Real.log_div hq.ne' hp.ne'] at hm'
  suffices Real.log (partition F 1 / (Fintype.card Ω : ℝ)) +
        mean F 1 G - mean F 1 F ≤
      Real.log (partition G 1 / (Fintype.card Ω : ℝ)) by
    simpa only [partition, one_mul] using this
  rw [Real.log_div hp.ne' hc.ne', Real.log_div hq.ne' hc.ne']
  linarith

variable {V : Type} [Fintype V] {m ℓ t : ℕ} [Nonempty (Fin m ≃ V)]
variable {H L R : V → Finset V} {b : ℝ}

private theorem kernels (m : ℕ) (hm : 1 ≤ m) :
    (∑ t ∈ Ioc 0 m, kernel m t / (t : ℝ)) = (1-1/(m : ℝ)^2)/12 ∧
    (∑ t ∈ Ioc 0 m, kernel m t / (t : ℝ)^2) ≤ 2 / (m : ℝ) := by
  have he : Ioc 0 m = Icc 1 m := by ext; simp; omega
  rw [he]
  exact ⟨kernelSum _ hm, kernelRemainder _ hm⟩

private theorem live_weighted (h : pairModel (2*ℓ) H)
    (hr : pairRegime m (2*ℓ) ((ℓ:ℝ)/m)) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Ioc 0 m) :
    let F := pairExponent m H ((ℓ:ℝ)/m)
    |-((ℓ:ℝ)/m) * (offset F b (livePairs H t) / t) -
        b * ((ℓ:ℝ)^3/m) * (kernel m t / t)| ≤
      2 * ((ℓ:ℝ)^2/m) * pairError m (2*ℓ) t ((ℓ:ℝ)/m) := by
  let F := pairExponent m H ((ℓ:ℝ)/m)
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by have := hr.1; omega)
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp ht).1
  have hu : (t:ℝ)/m ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr (mem_Ioc.mp ht).2)
  have he := pairError_nonneg m (2*ℓ) t hr.2.2.1
  have hd := adjacent_offset h hr hb ht
  have hs := mul_le_mul_of_nonneg_left hd (show 0 ≤ (ℓ:ℝ)/m/t by positivity)
  dsimp only
  rw [live_pairs_offset _ _ h ht]
  calc
    _ = (ℓ:ℝ)/m/t * |offset F b (pairComponent H t) +
        b*((ℓ:ℝ)/m)*(m*ℓ)*kernel m t| := by
      rw [← abs_of_nonneg (show 0 ≤ (ℓ:ℝ)/m/t by positivity), ← abs_mul, ← abs_neg (_*_)]
      congr 1
      dsimp [F]
      field_simp
      ring
    _ ≤ _ := hs
    _ = (t:ℝ)/m * (2 * ((ℓ:ℝ)^2/m) * pairError m (2*ℓ) t ((ℓ:ℝ)/m)) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hu

theorem exponent_drift (h : pairModel (2*ℓ) H)
    (hr : pairRegime m (2*ℓ) ((ℓ:ℝ)/m)) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    let F := pairExponent m H ((ℓ:ℝ)/m)
    |mean F b F - (mean F 0 F + b * ((ℓ:ℝ)^3/m * ((1 - 1/(m:ℝ)^2)/12)))| ≤
      2 * ((ℓ:ℝ)^2/m) * pairBudget m ℓ := by
  let F := pairExponent m H ((ℓ:ℝ)/m)
  have hd := sum_le_sum fun t ht => live_weighted h hr hb (t:=t) ht
  have hi := (abs_sum_le_sum_abs _ _).trans hd
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    (kernels _ (by have := hr.1; omega)).1] at hi
  have hh : offset F b F = -((ℓ:ℝ)/m) *
      (∑ t ∈ Ioc 0 m, offset F b (livePairs H t) / t) := by
    change offset F b (fun π => -((ℓ:ℝ)/m) * ∑ t ∈ Ioc 0 m, livePairs H t π / t) = _
    rw [offset_scale, offset_sum]
    simp only [offset_div]
  show |mean F b F - (mean F 0 F + _)| ≤ _
  rw [← sub_sub, ← offset, hh, ← mul_assoc b]
  exact hi.trans (mul_le_mul_of_nonneg_left (pairErrorSum m ℓ) (by positivity))

/-- A finite lower bound for the exponential moment of the log likelihood. -/
theorem pairLaw {V : Type} [Fintype V] {m ℓ : ℕ} [Nonempty (Fin m ≃ V)]
    {H L R : V → Finset V} (h : pairSplit ℓ H L R)
    (hr : pairRegime m (2*ℓ) ((ℓ:ℝ)/m)) (z : ℕ → ℝ)
    (hz : ∀ t ∈ Ioc 0 m, z t ≤ 3/4 ∧
      mean (pairExponent m H ((ℓ:ℝ)/m)) 0 (obstructionRatio H L R t) = z t)
    (hv : ∀ t ∈ Ioc 0 m, ∀ π : Fin m ≃ V, obstructionRatio H L R t π < 1) :
    (∑ t ∈ Ioc 0 m, -Real.log (1-z t)) + pairCorrection m ℓ ≤
      Real.log ((∑ π : Fin m ≃ V, Real.exp
        (∑ t ∈ Ioc 0 m, -Real.log (1-obstructionRatio H L R t π))) /
          Fintype.card (Fin m ≃ V)) := by
  let F := pairExponent m H ((ℓ:ℝ)/m)
  let G (π : Fin m ≃ V) := ∑ t ∈ Ioc 0 m, -Real.log (1-obstructionRatio H L R t π)
  have hd := integrateDrift F (mean F 0 F) ((ℓ:ℝ)^3/m * ((1 - 1/(m:ℝ)^2)/12))
      (2 * ((ℓ:ℝ)^2/m) * pairBudget m ℓ) fun b hb =>
    exponent_drift h.1 hr ⟨hb.1.le,hb.2.le⟩
  have he := exponent_drift h.1 hr (b:=1) ⟨zero_le_one,le_rfl⟩
  have hk := kernels m (by have := hr.1; omega)
  have hs := sum_le_sum fun t ht => kernel_offset_lower h hr ht (hz t ht).1 (hz t ht).2 (hv t ht)
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
    hk.1,← mean_sum] at hs
  have hc := mul_le_mul_of_nonneg_left hk.2 (show (0:ℝ) ≤ 8*(ℓ:ℝ)^2 by positivity)
  have hb := mul_le_mul_of_nonneg_left (pairErrorSum m ℓ)
    (show (0:ℝ) ≤ 40*((ℓ:ℝ)^2/m) by positivity)
  have hj := tilt_jensen F G
  change _ ≤ mean F 1 G at hs
  dsimp only [G,F] at *
  unfold pairCorrection
  linear_combination hj + hs + hc + hb + (abs_le.mp hd).1 + (abs_le.mp he).2

end RankTilt
