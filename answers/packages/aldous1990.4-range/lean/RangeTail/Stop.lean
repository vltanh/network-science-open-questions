module

public import RangeTail.Product

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RangeTail

variable {V : Type} [Fintype V]

private lemma step (W u v b y p z z' : ℝ)
    (hz : 0 < z) (hz' : 0 < z') (hw : W ≤ z') (eq : z' = z * (1-p))
    (hp : 0 ≤ p) (hb : u ≤ b) (hy : y ≤ u-v) :
    W * u / z - W * v / z' ≤
      u - v - y + p * (b-u) + W * (1 / z' * (y - p * b)) := by
  have h : 0 ≤ u - v - y + p * (b-u) :=
    add_nonneg (sub_nonneg.mpr hy) (mul_nonneg hp (sub_nonneg.mpr hb))
  calc
    _ = W/z' * (u - v - y + p * (b-u)) + W * (1 / z' * (y - p * b)) := by
      field_simp
      rw [eq]
      ring
    _ ≤ _ := by
      gcongr
      exact mul_le_of_le_one_left h ((div_le_one hz').mpr hw)

/-- Stopping the survival product controls each state's contribution to the range. See `lem:survival`. -/
theorem survival (p U B Y : ℕ → ℝ) (m : ℕ) (a η : ℝ)
    (ha : 1 ≤ a) (he : 0 < η) (hp : ∀ i < m, 0 ≤ p i ∧ a * p i < 1)
    (h0 : U 0 = 1) (hU : ∀ i ≤ m, 0 ≤ U i ∧ U i ≤ 1)
    (hB : ∀ i < m, U i ≤ B i) (hY : ∀ i < m, Y i ≤ U i - U (i+1)) :
    weight p a m ≤ U m + η ^ (a - 1) + loss p U B Y m +
      weight p a m * deviation p B Y η m := by
  obtain ⟨hw, hpow⟩ := weight_power p m a ha hp
  have hz := Z_pos p m a ha hp
  have hle (i : ℕ) (hi : i ≤ m) : weight p a m ≤ Z p i := by
    have h1 : Z p m ≤ 1 := by
      simpa [Z] using Z_anti p m a ha hp (Nat.zero_le m) le_rfl
    exact hpow.trans ((Real.rpow_le_self_of_le_one (hz m le_rfl).le h1 ha).trans
      (Z_anti p m a ha hp hi le_rfl))
  have hex : ∃ j, j = m ∨ Z p j ≤ η := ⟨m, Or.inl rfl⟩
  let t := Nat.find hex
  have ht : t ≤ m := Nat.find_min' hex (.inl rfl)
  have hs : t = m ∨ Z p t ≤ η := Nat.find_spec hex
  let W := weight p a m
  let F (i : ℕ) := W * U (min i t) / Z p (min i t)
  have F0 : F 0 = W := by simp [F, h0, Z]
  have Fm : F m ≤ U m + η ^ (a-1) := by
    dsimp [F]
    rw [min_eq_right ht, mul_div_right_comm]
    have h1 := (hU m le_rfl).1
    rcases hs with heq | hlt
    · rw [heq]
      exact (mul_le_of_le_one_left h1 ((div_le_one (hz m le_rfl)).mpr
        (hle m le_rfl))).trans (le_add_of_nonneg_right (by positivity))
    · have hr : W / Z p t ≤ (Z p t) ^ (a-1) := by
        rw [Real.rpow_sub_one (hz t ht).ne']
        exact div_le_div_of_nonneg_right (hpow.trans
          (Real.rpow_le_rpow (hz m le_rfl).le (Z_anti p m a ha hp ht le_rfl)
            (by linarith))) (hz t ht).le
      exact (mul_le_of_le_one_right (div_nonneg hw.le (hz t ht).le)
        (hU t ht).2).trans ((hr.trans (Real.rpow_le_rpow (hz t ht).le hlt
          (sub_nonneg.mpr ha))).trans (le_add_of_nonneg_left h1))
  have gap (i : ℕ) (hi : i ∈ range m) :
      F i - F (i+1) ≤ U i - U (i+1) - Y i + p i * (B i - U i) +
        W * (H p η i * (Y i - p i * B i)) := by
    have hi' := mem_range.mp hi
    by_cases hit : i < t
    · have he' : η < Z p i := lt_of_not_ge fun h => Nat.find_min hex hit (.inr h)
      simp only [F, min_eq_left hit.le, min_eq_left (show i+1 ≤ t from hit), H, ite_eq_left he']
      exact step _ _ _ _ _ _ _ _ (hz i hi'.le) (hz _ hi') (hle _ hi')
        (Z_next p i) (hp i hi').1 (hB i hi') (hY i hi')
    · have hti := le_of_not_gt hit
      have he' : Z p i ≤ η := (Z_anti p m a ha hp hti hi'.le).trans
        (hs.resolve_left (by omega))
      simp only [F, min_eq_right hti, min_eq_right (Nat.le_succ_of_le hti), H,
        ite_eq_right (not_lt.mpr he'), sub_self, zero_mul, mul_zero, add_zero]
      exact add_nonneg (sub_nonneg.mpr (hY i hi'))
        (mul_nonneg (hp i hi').1 (sub_nonneg.mpr (hB i hi')))
  have h := sum_le_sum gap
  rw [sum_range_sub', F0, sum_add_distrib, ← mul_sum] at h
  change W - F m ≤ loss p U B Y m + W * deviation p B Y η m at h
  change W ≤ U m + η ^ (a - 1) + loss p U B Y m + W * deviation p B Y η m
  linarith only [h,Fm]

end RangeTail
