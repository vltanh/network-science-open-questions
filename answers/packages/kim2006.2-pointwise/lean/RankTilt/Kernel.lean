module

public import RankTilt.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

theorem liveSum {m t : ℕ} (ht : t ≤ m) : ∑ i ∈ range m, alive t i = t := by
  unfold alive
  rw [sum_boole, show {i ∈ range m | i < t} = range t by
    ext i
    rw [mem_filter, mem_range, mem_range]
    omega]
  simp

theorem liveJoint {m s t : ℕ} (hs : s ≤ m) :
    ∑ i ∈ range m, alive s i * alive t i = (min s t : ℕ) := by
  rw [← liveSum ((min_le_left s t).trans hs)]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases h : i < s
  · simp [alive, h, lt_min_iff]
  · simp [alive, h, lt_min_iff]

theorem rankDifference {m s t : ℕ} (hm : 1 ≤ m) (hs : s ≤ m) (ht : t ≤ m) :
    (∑ i ∈ range m, ∑ j ∈ range m, (alive s i - alive s j) * (alive t i - alive t j)) =
    2 * (m : ℝ)^2 * covariance m s t := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have cross : (∑ i ∈ range m, ∑ j ∈ range m, alive s i * alive t j) = (s : ℝ) * t := by
    simp only [← mul_sum, ← sum_mul, liveSum hs, liveSum ht]
  have diag := liveJoint (t := t) hs
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  rw [cross, sum_comm (f := fun i j => alive s j * alive t i), cross]
  simp only [sum_const, nsmul_eq_mul, card_range, ← mul_sum, diag]
  unfold covariance
  field_simp
  ring

/-- Under independent ranks the product of the swap tests has mean four times the squared covariance. -/
theorem independentRanks (m s t : ℕ) (hm : 1 ≤ m) (hs : s ≤ m) (ht : t ≤ m) :
    (∑ i ∈ range m, ∑ j ∈ range m, ∑ k ∈ range m, ∑ l ∈ range m,
      swapTest s i j k l * swapTest t i j k l) =
    4 * (m : ℝ)^4 * covariance m s t ^ 2 := by
  let f := fun i j => (alive s i - alive s j) * (alive t i - alive t j)
  have hsum : (∑ i ∈ range m, ∑ j ∈ range m, f i j) =
      2 * (m : ℝ)^2 * covariance m s t := rankDifference hm hs ht
  calc
    _ = (∑ i ∈ range m, ∑ j ∈ range m, f i j) *
        (∑ k ∈ range m, ∑ l ∈ range m, f k l) := by
      rw [sum_mul]
      refine sum_congr rfl (fun i _ => ?_)
      rw [sum_mul]
      refine sum_congr rfl (fun j _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun k _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun l _ => ?_)
      unfold f swapTest
      ring
    _ = _ := by rw [hsum]; ring

private def mass (m s t : ℕ) : ℝ := covariance m s t ^ 2 / (s : ℝ) / (t : ℝ)

theorem covariance_symm (m s t : ℕ) : covariance m s t = covariance m t s := by
  unfold covariance
  rw [min_comm, mul_comm (s : ℝ)]

private theorem mass_symm (m s t : ℕ) : mass m s t = mass m t s := by
  unfold mass
  rw [covariance_symm]
  ring

private theorem mass_lower {m s t : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (h : s ≤ t) :
    mass m s t = (s : ℝ) * (((m : ℝ)-t)^2 / ((t : ℝ) * (m : ℝ)^4)) := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsp : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have htp : 0 < (t : ℝ) := Nat.cast_pos.mpr (hs.trans h)
  unfold mass covariance
  rw [min_eq_left h]
  field_simp

private theorem sumMass {m n t : ℕ} (hm : 1 ≤ m) (h : n ≤ t) :
    (∑ s ∈ Icc 1 n, mass m s t) =
    ((n : ℝ) * (n+1) / 2) * (((m : ℝ)-t)^2 / ((t : ℝ) * (m : ℝ)^4)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih (by omega), mass_lower hm (by omega) h]
    push_cast
    ring

private theorem squareMass {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∑ t ∈ Icc 1 n, ∑ s ∈ Icc 1 n, mass m s t) =
    (n : ℝ) * (n+1) * (6*(m : ℝ)^2 - 4*m*(2*n+1) + 3*n*(n+1)) / (12*(m : ℝ)^4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), sumMass hm le_rfl]
    have h : (∑ t ∈ Icc 1 n, ∑ s ∈ Icc 1 (n+1), mass m s t) =
        (∑ t ∈ Icc 1 n, ∑ s ∈ Icc 1 n, mass m s t) +
        (∑ t ∈ Icc 1 n, mass m t (n+1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun t _ => ?_)
      rw [sum_Icc_succ_top (by omega), mass_symm m (n+1) t]
    rw [h, ih, sumMass hm (Nat.le_succ n)]
    have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    push_cast
    field_simp
    ring

/-- The finite double sum that fixes the coefficient of the drift. -/
theorem kernelSum (m : ℕ) (hm : 1 ≤ m) :
    (∑ t ∈ Icc 1 m, kernel m t / (t : ℝ)) = (1-1/(m : ℝ)^2)/12 := by
  have h : (∑ t ∈ Icc 1 m, kernel m t / (t : ℝ)) =
      (∑ t ∈ Icc 1 m, ∑ s ∈ Icc 1 m, mass m s t) := by
    simp only [mass, kernel, div_eq_mul_inv, sum_mul]
  rw [h, squareMass hm]
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  field_simp
  ring

private def triangle (m s t : ℕ) : ℝ :=
  if s ≤ t then 1 / ((t : ℝ) * (m : ℝ)^2) else 0

private theorem triangle_nonneg (m s t : ℕ) : 0 ≤ triangle m s t := by
  unfold triangle
  split <;> positivity

private theorem triangle_sum {m : ℕ} (hm : 1 ≤ m) :
    (∑ t ∈ Icc 1 m, ∑ s ∈ Icc 1 m, triangle m s t) = 1 / (m : ℝ) := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  calc
    _ = ∑ _t ∈ Icc 1 m, 1 / (m : ℝ)^2 := by
      refine sum_congr rfl (fun t ht => ?_)
      obtain ⟨h1,h2⟩ := mem_Icc.mp ht
      have htp : 0 < (t : ℝ) := Nat.cast_pos.mpr h1
      have hf : {s ∈ Icc 1 m | s ≤ t} = Icc 1 t := by
        ext s
        simp only [mem_Icc, mem_filter]
        omega
      unfold triangle
      rw [← sum_filter, hf, sum_const, nsmul_eq_mul]
      simp only [Nat.card_Icc, Nat.add_sub_cancel]
      field_simp
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      field_simp

private theorem triangle_lower {m s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ m) :
    mass m s t / (s : ℝ) ≤ triangle m s t := by
  have hm := (hs.trans hst).trans ht
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsp : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have htp : 0 < (t : ℝ) := Nat.cast_pos.mpr (hs.trans hst)
  have htm : (t : ℝ) ≤ m := by exact_mod_cast ht
  rw [mass_lower hm hs hst, triangle, ite_eq_left hst]
  field_simp
  nlinarith

/-- The extra reciprocal-time factor gives an error of order one over m. -/
theorem kernelRemainder (m : ℕ) (hm : 1 ≤ m) :
    (∑ t ∈ Icc 1 m, kernel m t / (t : ℝ)^2) ≤ 2 / (m : ℝ) := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  calc
    _ ≤ ∑ t ∈ Icc 1 m, ∑ s ∈ Icc 1 m, (triangle m s t + triangle m t s) := by
      refine sum_le_sum (fun t ht => ?_)
      unfold kernel
      rw [div_eq_mul_inv, sum_mul]
      refine sum_le_sum (fun s hs => ?_)
      obtain ⟨hs1,hs2⟩ := mem_Icc.mp hs
      obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
      have hsp : 0 < (s : ℝ) := Nat.cast_pos.mpr hs1
      have htp : 0 < (t : ℝ) := Nat.cast_pos.mpr ht1
      rw [← inv_pow, pow_two (t : ℝ)⁻¹, ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv]
      change mass m s t / (t : ℝ) ≤ _
      rcases le_total s t with h | h
      · apply le_add_of_le_of_nonneg _ (triangle_nonneg _ _ _)
        exact (div_le_div_of_nonneg_left (by unfold mass; positivity) hsp
          (Nat.cast_le.mpr h)).trans (triangle_lower hs1 h ht2)
      · rw [mass_symm]
        exact le_add_of_nonneg_of_le (triangle_nonneg _ _ _) (triangle_lower ht1 h hs2)
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun t s => triangle m t s), triangle_sum hm]
      ring

end RankTilt
