module

public import PriceSample.Coefficients

@[expose] public section
open Set Function Topology Filter
open scoped Classical
noncomputable section

namespace PriceSample


variable {p a b : ℝ}

lemma rise_pos (ha : 0 < a) (i : ℕ) : 0 < rise a i := by
  induction i with
  | zero => exact one_pos
  | succ i ih =>
    apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ i+1 by positivity)
    rw [rise_step]
    exact mul_pos (by positivity) ih

private lemma rise_mono (ha : 0 < a) (h : a ≤ b) (i : ℕ) : rise a i ≤ rise b i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < i+1 by positivity)
    rw [rise_step, rise_step]
    exact mul_le_mul (by gcongr) ih (rise_pos ha i).le (by linarith [Nat.cast_nonneg (α:=ℝ) i])

lemma rise_sum (hp : 0 < p) (hu : p < 1) (ha : 0 < a) :
    Summable (fun i => rise a i * (1-p)^i) := by
  obtain ⟨n,hn⟩ := exists_nat_gt a
  apply (weight_sum hp hu n).of_nonneg_of_le (fun i =>
    (mul_pos (rise_pos ha i) (pow_pos (sub_pos.mpr hu) i)).le)
  intro i
  have h := rise_mono ha (show a ≤ n+1 by linarith) i
  rw [rise_choose,weight,one_pow,mul_one] at h
  exact mul_le_mul_of_nonneg_right h (pow_pos (sub_pos.mpr hu) i).le

private lemma integer_sum (hp : 0 < p) (hu : p < 1) (n : ℕ) :
    HasSum (fun i => rise n i * (1-p)^i) (1/p^n) := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, div_one]
    have h : ∀ i, rise 0 (i+1) = 0 := by
      intro i
      induction i with
      | zero => simpa using rise_step 0 0
      | succ i ih =>
        apply mul_left_cancel₀ (by positivity : ((i+1:ℕ)+1 : ℝ) ≠ 0)
        rw [rise_step,ih,mul_zero,mul_zero]
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one, h, rise_zero, zero_mul, pow_zero, one_mul, sub_self]
    exact hasSum_zero
  | succ n =>
    rw [Nat.cast_succ, rise_choose]
    have h : ‖1-p‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hu)]; linarith
    have z := hasSum_choose_mul_geometric_of_norm_lt_one n h
    rw [sub_sub_cancel] at z
    refine z.congr_fun fun i => ?_
    rw [weight, one_pow,mul_one,← Nat.choose_symm_add,Nat.add_comm n i]

private lemma evaluate {f g : ℕ → ℝ} {q X Y : ℝ}
    (s : HasSum (fun i => f i * q^i) X) (t : HasSum (fun i => g i * q^i) Y) :
    X*Y = ∑' i, product f g i * q^i := by
  have ns : Summable (fun i => ‖f i * q^i‖) := by
    simp only [Real.norm_eq_abs]
    exact s.summable.abs
  have nt : Summable (fun i => ‖g i * q^i‖) := by
    simp only [Real.norm_eq_abs]
    exact t.summable.abs
  rw [← s.tsum_eq, ← t.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ns nt]
  refine tsum_congr fun n => ?_
  rw [product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mem_antidiagonal.mp hi, pow_add]
  ring

/-- The binomial sample is a positive superposition of integer parameter shifts. See `thm:mixture`. -/
theorem shifts {d : ℕ} {c p : ℝ} {x : ℕ → ℝ}
    (hc : 1 < c) (hd : (d : ℝ) < c) (hp : 0 < p) (hu : p < 1)
    (hx : Profile c x) (j : ℕ) :
    let N := ∑' i, rise (c-1) i * (1-p)^i
    0 < N ∧ (∀ i, 0 < rise (c-d) i * (1-p)^i) ∧
      HasSum (fun i => rise (c-d) i * (1-p)^i * level x i j)
        (sample d p x j * N) := by
  intro N
  have hq := sub_pos.mpr hu
  have h0 : 0 < c := by linarith
  have sn := rise_sum hp hu (sub_pos.mpr hc)
  have nk (i : ℕ) := mul_pos (rise_pos (sub_pos.mpr hc) i) (pow_pos hq i)
  have wk (i : ℕ) := mul_pos (rise_pos (sub_pos.mpr hd) i) (pow_pos hq i)
  refine ⟨sn.tsum_pos (fun i => (nk i).le) 0 (nk 0),wk,?_⟩
  have bound (i : ℕ) : level x i j ≤ x j := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [level_next]
      exact (sub_le_self _ (levelProfile h0 hx i (j+1)).1.le).trans ih
  have hs : Summable (fun i => rise (c-d) i * (1-p)^i * level x i j) :=
    ((rise_sum hp hu (sub_pos.mpr hd)).mul_right (x j)).of_nonneg_of_le
      (fun i => (mul_pos (wk i) (levelProfile h0 hx i j).1).le)
      (fun i => mul_le_mul_of_nonneg_left (bound i) (wk i).le)
  let Y := ∑' i, rise (c-d) i * (1-p)^i * level x i j
  have v : HasSum (fun i => weight 1 (j+d) i * x (j+i) * (1-p)^i) (raw d p x j) := by
    refine (scaled_sum hp hu (Profile.bound h0 hx) (j+d) j).hasSum.congr_fun fun i => ?_
    rw [weight,weight,one_pow]
    ring
  have z : HasSum (fun i => rise (c-d) i * level x i j * (1-p)^i) Y := by
    refine hs.hasSum.congr_fun fun i => ?_
    ring
  have e := evaluate v sn.hasSum
  have u := evaluate z (integer_sum hp hu (j+d))
  rw [productIdentity d h0 hx j] at e
  rw [Nat.cast_add] at u
  have t : raw d p x j * N = Y*(1/p^(j+d)) := e.trans u.symm
  have eq : sample d p x j * N = Y := by
    rw [sample,mul_assoc,t]
    field_simp
  rw [eq]
  exact hs.hasSum

end PriceSample
