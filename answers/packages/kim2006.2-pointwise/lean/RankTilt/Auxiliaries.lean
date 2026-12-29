module

public import RankTilt.ComparisonLocal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

theorem sum_square_card {I : Type} (U : Finset I) (f : I → ℝ) :
    (∑ i ∈ U, f i)^2 ≤ U.card * ∑ i ∈ U, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq U (fun _ => 1) f

theorem sum_abs_bound {I : Type} (U : Finset I) {f : I → ℝ} {C : ℝ}
    (hf : ∀ i ∈ U, |f i| ≤ C) : |∑ i ∈ U, f i| ≤ U.card * C :=
  (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_card_nsmul U (fun i => |f i|) C hf)

variable {V : Type} [Fintype V] {m : ℕ}

/-- Average over auxiliary labels, excluding collisions and the fixed labels. -/
def auxiliaries (m : ℕ) (S : Finset V) (f : V → V → ℝ) : ℝ :=
  (∑ i ∈ Sᶜ, ∑ j ∈ (insert i S)ᶜ, f i j) / (m:ℝ)^2

theorem auxiliaries_bound (hm : Fintype.card V = m) (hm' : 0 < m)
    (S : Finset V) (f : V → V → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ i, i ∉ S → ∀ j, j ∉ insert i S → |f i j| ≤ B) :
    |auxiliaries m S f| ≤ B := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm'
  have hc (U : Finset V) : (U.card:ℝ) ≤ m := by
    exact_mod_cast (card_le_univ U).trans_eq hm
  rw [auxiliaries,abs_div,abs_of_nonneg (sq_nonneg (m:ℝ)),div_le_iff₀ (by positivity)]
  have hi (i) (hi : i ∈ Sᶜ) : |∑ j ∈ (insert i S)ᶜ, f i j| ≤ m*B := by
    apply (sum_abs_bound _ (fun j hj => h i (mem_compl.mp hi) j (mem_compl.mp hj))).trans
    exact mul_le_mul_of_nonneg_right (hc _) hb
  apply (sum_abs_bound _ hi).trans
  exact (mul_le_mul_of_nonneg_right (hc _) (show 0 ≤ (m:ℝ)*B by positivity)).trans_eq (by ring)

theorem auxiliary_error (hm : 0 < m) (S : Finset V) (f : V → V → ℝ)
    (A B : ℝ) (G : V → ℝ) (hg : ∀ i, 0 ≤ G i)
    (hr : ∀ i, |∑ j, f i j| ≤ m * A) (hc : ∀ i j, |f i j| ≤ G i)
    (hs : (∑ i, G i) ≤ m * B) :
    |(∑ i, ∑ j, f i j) / (m:ℝ)^2 - auxiliaries m S f| ≤
      (S.card * A + (S.card+1:ℝ)*B)/m := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hi (i) : |∑ j ∈ insert i S, f i j| ≤ (S.card+1:ℝ)*G i := by
    apply (sum_abs_bound _ (fun j _ => hc i j)).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_insert_le i S) (hg i)
  have ht : |∑ i ∈ Sᶜ, ∑ j ∈ insert i S, f i j| ≤ (S.card+1:ℝ)*(m*B) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun i _ => hi i)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun i _ _ => hg i)).trans hs) (by positivity)
  rw [auxiliaries,← sub_div,abs_div,abs_of_nonneg (sq_nonneg (m:ℝ)),div_le_iff₀ (by positivity)]
  rw [← sum_add_sum_compl S (fun i => ∑ j, f i j),add_sub_assoc,← sum_sub_distrib]
  apply (abs_add_le _ _).trans
  have he (i : V) :
      (∑ j, f i j) - (∑ j ∈ (insert i S)ᶜ, f i j) = ∑ j ∈ insert i S, f i j :=
    sub_eq_of_eq_add (sum_add_sum_compl (insert i S) (f i)).symm
  rw [sum_congr rfl (fun i _ => he i)]
  apply (add_le_add (sum_abs_bound _ (fun i _ => hr i)) ht).trans_eq
  field_simp

theorem probability_le {t : ℕ} (ht : t ≤ m) (hm : 0 < m) : (t:ℝ)/m ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr ht)

omit [Fintype V] in
theorem centred_le (π : Fin m ≃ V) {t : ℕ} (ht : t ≤ m) (hm : 0 < m) (i : V) :
    |centredSite π t i| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨by linarith [present_le π t i,show 0 ≤ (t:ℝ)/m by positivity],
    by linarith [present_nonneg π t i,probability_le ht hm]⟩

omit [Fintype V] in
theorem present_diff_le (π : Fin m ≃ V) (t : ℕ) (i j : V) :
    |present π t i - present π t j| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨by linarith [present_le π t i,present_nonneg π t j],
    by linarith [present_nonneg π t i,present_le π t j]⟩

omit [Fintype V] in
theorem present_diff_add (π : Fin m ≃ V) (t : ℕ) (i j : V) :
    |present π t i - present π t j| ≤ present π t i + present π t j := by
  simpa only [abs_of_nonneg (present_nonneg π t _)] using abs_sub (present π t i) (present π t j)

omit [Fintype V] in
theorem centred_add (π : Fin m ≃ V) (t : ℕ) (i : V) :
    |centredSite π t i| ≤ present π t i + (t:ℝ)/m := by
  simpa only [centredSite,abs_of_nonneg (present_nonneg π t i),
    abs_of_nonneg (show 0 ≤ (t:ℝ)/m by positivity)] using abs_sub (present π t i) ((t:ℝ)/m)

theorem centred_auxiliary (π : Fin m ≃ V) (hm : 0 < m) {t : ℕ} (ht : t ≤ m)
    (e f : V) (S : Finset V) :
    |centredSite π t e * centredSite π t f -
      auxiliaries m S (fun i j => signedTest e i f j t π)| ≤
      (S.card * (present π t f + (t:ℝ)/m) +
        (S.card+1:ℝ) * (present π t e + (t:ℝ)/m))/m := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hcard : Fintype.card V = m := (Fintype.card_congr π.symm).trans (Fintype.card_fin _)
  have hs (i : V) : (∑ j, (present π t i-present π t j)) = m * centredSite π t i := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,hcard,present_total π ht,
      centredSite,mul_sub,mul_div_cancel₀ _ hp.ne']
  have hr (i : V) : (∑ j, signedTest e i f j t π) =
      (present π t e-present π t i)*(m * centredSite π t f) := by
    rw [← hs f,mul_sum]
    rfl
  have he : (∑ i, ∑ j, signedTest e i f j t π) / (m:ℝ)^2 =
      centredSite π t e * centredSite π t f := by
    rw [sum_congr rfl (fun i _ => hr i),← sum_mul,hs]
    field_simp
  rw [← he]
  refine auxiliary_error hm S _ _ _ (fun i => present π t e + present π t i)
    (fun i => add_nonneg (present_nonneg _ _ _) (present_nonneg _ _ _)) ?_ ?_ ?_
  · intro i
    rw [hr i,abs_mul,abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_left (by positivity) (present_diff_le _ _ _ _)).trans
      (mul_le_mul_of_nonneg_left (centred_add _ _ _) hp.le)
  · intro i j
    rw [signedTest,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (present_diff_le _ _ _ _)).trans
      (present_diff_add _ _ _ _)
  · rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,hcard,present_total π ht,
      mul_add,mul_div_cancel₀ _ hp.ne']

theorem mean_auxiliaries {Ω : Type} [Fintype Ω] (F g : Ω → ℝ) (b : ℝ) (S : Finset V)
    (f : V → V → Ω → ℝ) :
    mean F b (fun π => g π * auxiliaries m S (fun i j => f i j π)) =
      auxiliaries m S (fun i j => mean F b (fun π => g π * f i j π)) := by
  simp only [auxiliaries,← mul_div_assoc,mul_sum]
  rw [mean_div,mean_sum]
  congr 1
  exact sum_congr rfl (fun i _ => mean_sum F b _ (fun j π => g π * f i j π))


variable [Nonempty (Fin m ≃ V)]

theorem average_collision (F g : (Fin m ≃ V) → ℝ) (b : ℝ) (hm : 0 < m)
    {t : ℕ} (ht : t ≤ m) (e f : V) (S : Finset V) (c : ℝ)
    (he : mean F b (fun π => |g π| * (present π t e + (t:ℝ)/m)) ≤ c)
    (hf : mean F b (fun π => |g π| * (present π t f + (t:ℝ)/m)) ≤ c) :
    |mean F b (fun π => g π * (centredSite π t e * centredSite π t f)) -
      auxiliaries m S (fun i j => mean F b (fun π => g π * signedTest e i f j t π))| ≤
        (2 * S.card + 1) * c / m := by
  rw [← mean_auxiliaries F g b S (fun i j => signedTest e i f j t),← mean_sub]
  apply (mean_abs _ _ _).trans
  let A := fun v π => |g π| * (present π t v + (t:ℝ)/m)
  apply le_trans (b := mean F b (fun π =>
    ((S.card:ℝ)*A f π + (S.card+1:ℝ)*A e π)/m))
  · refine mean_mono F b (fun π => ?_)
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_left (centred_auxiliary π hm ht e f S)
      (abs_nonneg _)).trans_eq (by unfold A; ring)
  · rw [mean_div,mean_add,mean_scale,mean_scale]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (add_le_add (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left he (show 0 ≤ (S.card+1:ℝ) by positivity))).trans_eq (by ring)


end RankTilt
