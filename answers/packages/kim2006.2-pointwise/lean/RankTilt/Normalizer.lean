module

public import RankTilt.Kernel
public import RankTilt.Gain
public import RankTilt.Tilt

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem mean_mono {g h : Ω → ℝ} (F : Ω → ℝ) (b : ℝ) (hgh : ∀ x, g x ≤ h x) :
    mean F b g ≤ mean F b h :=
  sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hgh x) (tilted_pos F b x).le)

theorem mean_const (F : Ω → ℝ) (b c : ℝ) : mean F b (fun _ => c) = c := by
  simp only [mean, ← sum_mul, tilted_sum, one_mul]

omit [Nonempty Ω] in
theorem mean_sub (F g h : Ω → ℝ) (b : ℝ) :
    mean F b (fun x => g x - h x) = mean F b g - mean F b h := by
  simp only [mean, mul_sub, sum_sub_distrib]

omit [Nonempty Ω] in
theorem mean_add (F g h : Ω → ℝ) (b : ℝ) :
    mean F b (fun x => g x + h x) = mean F b g + mean F b h := by
  simp only [mean, mul_add, sum_add_distrib]

omit [Nonempty Ω] in
theorem mean_scale (F g : Ω → ℝ) (b c : ℝ) :
    mean F b (fun x => c * g x) = c * mean F b g := by
  simp only [mean, mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  ring

omit [Nonempty Ω] in
theorem mean_sum {I : Type} (F : Ω → ℝ) (b : ℝ) (s : Finset I) (g : I → Ω → ℝ) :
    mean F b (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, mean F b (g i) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

theorem expectedGain (F g : Ω → ℝ) (b z V : ℝ)
    (h : mean F b (fun x => (g x - z)^2) ≤ V) :
    |mean F b (fun x => gain (g x)) - gain z - gainSlope z * (mean F b g - z)| ≤
      16 * V := by
  let r := fun x => gain (g x) - gain z - gainSlope z * (g x - z)
  have eq : mean F b r =
      mean F b (fun x => gain (g x)) - gain z - gainSlope z * (mean F b g - z) := by
    unfold r
    rw [mean_sub, mean_sub, mean_const, mean_scale, mean_sub, mean_const]
  have hp : 0 ≤ mean F b r := by
    have h0 := mean_mono F b (g := fun _ => 0) (h := r)
      (fun x => (gainRemainder (g x) z).1)
    simpa only [mean_const] using h0
  rw [← eq, abs_of_nonneg hp]
  have hu := mean_mono F b (g := r) (h := fun x => 16 * (g x-z)^2)
      (fun x => (gainRemainder (g x) z).2)
  rw [mean_scale] at hu
  linarith

theorem denominator_pos {t : ℕ} {z : ℝ} (ht : 1 ≤ t) (hz : z ≤ 3/4) :
    0 < denominator t z := by
  have h : (1:ℝ) ≤ t := Nat.one_le_cast.mpr ht
  unfold denominator
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem centeredMean (F g P Q C : Ω → ℝ) (b ℓ p z : ℝ) (t : ℕ) (ht : 1 ≤ t)
    (hz : z ≤ 3/4)
    (hd : ∀ x, t * (2 * (t : ℝ) - 1) * (g x - z) =
      (1-2*ℓ*p)*P x + (1-p)*Q x - C x) :
    gainSlope z * (mean F b g - z) =
      ((1-2*ℓ*p)*mean F b P + (1-p)*mean F b Q - mean F b C) / denominator t z := by
  have he := congrArg (mean F b) (funext hd)
  rw [mean_scale, mean_sub, mean_const, mean_sub, mean_add, mean_scale, mean_scale] at he
  rw [← he, gainSlope, min_eq_left hz, denominator]
  have hp : 0 < (t : ℝ) * (2*t-1) := by
    have ht' : (1:ℝ) ≤ t := Nat.one_le_cast.mpr ht
    exact mul_pos (by linarith) (by linarith)
  rw [← div_div, mul_div_cancel_left₀ _ hp.ne']
  ring

private theorem driftError (m t : ℕ) (ht : t ∈ Icc 1 m)
    (b ℓ a W z P Q C R S : ℝ) (hb : b ∈ Set.Ioo (0:ℝ) 1) (hz : z ≤ 3/4)
    (hpair : |P + b*a*W*kernel m t| ≤ R) (hrest : |Q| + |C| ≤ S) :
    |((1-2*ℓ*(t/m))*P + (1-(t : ℝ)/m)*Q - C) / denominator t z -
      b*a^2*W*(kernel m t / t)| ≤
    (|1-2*ℓ*(t/m)| * R + S) / denominator t z
      + |a * W * kernel m t * ((2*ℓ*(t/m)-1)/denominator t z - a/t)| := by
  obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
  have hp := denominator_pos ht1 hz
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (ht1.trans ht2)
  have hu : |1-(t:ℝ)/m| ≤ 1 := by
    have ht' : (t:ℝ)/m ≤ 1 := (div_le_one hm).mpr (Nat.cast_le.mpr ht2)
    exact abs_le.mpr ⟨by linarith, by linarith [div_nonneg (Nat.cast_nonneg t) hm.le]⟩
  have he : ((1-2*ℓ*(t/m))*P + (1-(t : ℝ)/m)*Q - C) / denominator t z
      - b*a^2*W*(kernel m t / t) =
      ((1-2*ℓ*(t/m))*(P+b*a*W*kernel m t) + ((1-(t : ℝ)/m)*Q - C)) / denominator t z
      + b * (a * W * kernel m t * ((2*ℓ*(t/m)-1)/denominator t z - a/t)) := by
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hp]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hp.le
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hpair (abs_nonneg _)
    · refine (abs_sub _ _).trans (le_trans ?_ hrest)
      rw [abs_mul]
      exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) hu) _
  · rw [abs_mul, abs_of_pos hb.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hb.2.le

private theorem stepMean (m t : ℕ) (ht : t ∈ Icc 1 m)
    (F g P Q C : Ω → ℝ) (b ℓ a W z V R S : ℝ) (hb : b ∈ Set.Ioo (0:ℝ) 1) (hz : z ≤ 3/4)
    (hd : ∀ x, t * (2 * (t : ℝ) - 1) * (g x - z) =
      (1-2*ℓ*(t/m))*P x + (1-(t : ℝ)/m)*Q x - C x)
    (hvar : mean F b (fun x => (g x - z)^2) ≤ V)
    (hpair : |mean F b P + b*a*W*kernel m t| ≤ R)
    (hrest : |mean F b Q| + |mean F b C| ≤ S) :
    |mean F b (fun x => gain (g x)) - (gain z + b*a^2*W*(kernel m t / t))| ≤
      stepError m t ℓ a W z V R S := by
  have hu := expectedGain F g b z V hvar
  rw [centeredMean F g P Q C b ℓ ((t:ℝ)/m) z t (mem_Icc.mp ht).1 hz hd] at hu
  have hd' := driftError m t ht b ℓ a W z _ _ _ R S hb hz hpair hrest
  rw [stepError, add_assoc, ← sub_sub]
  exact (abs_sub_le _ _ _).trans (add_le_add hu hd')

/-- Integrate the per-step expansion and sum the main term exactly. -/
theorem normalizer {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (m : ℕ) (hm : 1 ≤ m) (ℓ a W : ℝ) (v P Q C : ℕ → Ω → ℝ) (z V R S : ℕ → ℝ)
    (hz : ∀ t ∈ Icc 1 m, z t ≤ 3/4)
    (hdelta : ∀ t ∈ Icc 1 m, ∀ x, t * (2 * (t : ℝ) - 1) * (v t x - z t) =
      (1-2*ℓ*(t/m))*P t x + (1-(t : ℝ)/m)*Q t x - C t x)
    (hvar : ∀ b ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Icc 1 m,
      mean (smooth m v) b (fun x => (v t x - z t)^2) ≤ V t)
    (hpair : ∀ b ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Icc 1 m,
      |mean (smooth m v) b (P t) + b*a*W*kernel m t| ≤ R t)
    (hrest : ∀ b ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Icc 1 m,
      |mean (smooth m v) b (Q t)| + |mean (smooth m v) b (C t)| ≤ S t) :
    |Real.log ((∑ x, Real.exp (smooth m v x)) / (Fintype.card Ω : ℝ))
      - ((∑ t ∈ Icc 1 m, gain (z t)) + a^2 * W * (1-1/(m : ℝ)^2)/24)| ≤
      ∑ t ∈ Icc 1 m, stepError m t ℓ a W (z t) (V t) (R t) (S t) := by
  have h : ∀ b ∈ Set.Ioo (0:ℝ) 1,
      |mean (smooth m v) b (smooth m v) -
        ((∑ t ∈ Icc 1 m, gain (z t)) + b*(a^2 * W * (1-1/(m : ℝ)^2)/12))| ≤
      ∑ t ∈ Icc 1 m, stepError m t ℓ a W (z t) (V t) (R t) (S t) := by
    intro b hb
    have hsum : mean (smooth m v) b (smooth m v) =
        ∑ t ∈ Icc 1 m, mean (smooth m v) b (fun x => gain (v t x)) :=
      mean_sum _ _ _ (fun t x => gain (v t x))
    have hker : b*(a^2 * W * (1-1/(m : ℝ)^2)/12) =
        ∑ t ∈ Icc 1 m, b*a^2*W*(kernel m t / t) := by
      rw [← mul_sum, kernelSum m hm]
      ring
    rw [hsum, hker, ← sum_add_distrib, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun t ht =>
      stepMean m t ht (smooth m v) (v t) (P t) (Q t) (C t) b ℓ a W (z t) (V t) (R t) (S t)
        hb (hz t ht) (hdelta t ht) (hvar b hb t ht) (hpair b hb t ht) (hrest b hb t ht)))
  have hu := integrateDrift (smooth m v) _ _ _ h
  rw [div_div, show (12:ℝ)*2 = 24 by norm_num] at hu
  exact hu

end RankTilt
