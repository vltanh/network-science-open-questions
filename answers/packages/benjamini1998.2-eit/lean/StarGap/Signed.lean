module

public import StarGap.Atom

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {Ω I C : Type} [Fintype I]

theorem quadratic_sum (S : Finset Ω) (w : Ω → ℝ) (a : I → ℝ) (Y : I → Ω → ℝ) :
    (∑ x ∈ S, w x * (mix a Y x)^2) =
      ∑ i, ∑ j, a i * a j * (∑ x ∈ S, w x * (Y i x * Y j x)) := by
  simp only [mix, pow_two, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun x _ => ?_
  ring

theorem square_cs (S : Finset Ω) (w f : Ω → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) :
    (∑ x ∈ S, w x * f x)^2 ≤ (∑ x ∈ S, w x) * ∑ x ∈ S, w x * (f x)^2 := by
  have h :
      (∑ x ∈ S, ∑ y ∈ S, (w x * f x) * (w y * f y) * 2) ≤
      ∑ x ∈ S, ∑ y ∈ S, (w x * (w y * (f y)^2) + w x * (f x)^2 * w y) := by
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    nlinarith only [mul_nonneg (mul_nonneg (hw x hx) (hw y hy)) (sq_nonneg (f x - f y))]
  simp only [← sum_mul, ← mul_sum, sum_add_distrib] at h
  nlinarith only [h]

theorem moments_cs (S : Finset Ω) (w : Ω → ℝ) (A : Ω → Prop)
    (a : I → ℝ) (Y : I → Ω → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (ha : ∑ i, a i = 1)
    (hmean : ∀ i, ∑ x ∈ S, w x * Y i x = 1)
    (hsupp : ∀ x ∈ S, ¬ A x → ∀ i, Y i x = 0) :
    1 ≤ eventMass S w A * ∑ x ∈ S, w x * (mix a Y x)^2 := by
  have hz : ∀ x ∈ S, ¬ A x → mix a Y x = 0 := by
    intro x hx h
    simp [mix, hsupp x hx h]
  have hmean' : (∑ x ∈ S, w x * mix a Y x) = 1 := by
    calc
      _ = ∑ x ∈ S, ∑ i, a i * (w x * Y i x) := by
        refine sum_congr rfl fun x _ => ?_
        rw [mix, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        ring
      _ = _ := by rw [sum_comm]; simpa only [← mul_sum, hmean, mul_one] using ha
  have hm : (∑ x ∈ S.filter A, w x * mix a Y x) = 1 :=
    (sum_subset (filter_subset A S) fun x hx ha' => by
      rw [hz x hx (fun h => ha' (mem_filter.mpr ⟨hx, h⟩)), mul_zero]).trans hmean'
  have hc := square_cs (S.filter A) w (mix a Y) fun x hx => hw _ (mem_filter.mp hx).1
  have hzero : (∑ x ∈ S.filter A, w x * (mix a Y x)^2) =
      ∑ x ∈ S, w x * (mix a Y x)^2 :=
    sum_subset (filter_subset A S) fun x hx ha' => by
      rw [hz x hx (fun h => ha' (mem_filter.mpr ⟨hx, h⟩))]
      ring
  have hevent : (∑ x ∈ S.filter A, w x) = eventMass S w A := by
    rw [sum_filter, eventMass]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : A x <;> simp [h]
  rw [hm, one_pow, hzero, hevent] at hc
  exact hc

omit [Fintype I] in
theorem overlap_expansion (U : Finset C) (parts : I → Finset C) (b : C → ℝ)
    (hU : ∀ i, parts i ⊆ U) (i j : I) :
    overlapCost parts b i j =
      ∑ F ∈ U.powerset, (∏ c ∈ F, (b c - 1)) * hit (F ⊆ parts i) * hit (F ⊆ parts j) := by
  calc
    _ = ∏ c ∈ parts i ∩ parts j, (b c - 1 + 1) := by simp [overlapCost]
    _ = ∑ F ∈ (parts i ∩ parts j).powerset, ∏ c ∈ F, (b c - 1) := prod_add_one _
    _ = _ := by
      have h : (parts i ∩ parts j).powerset =
          U.powerset.filter (fun F => F ⊆ parts i ∧ F ⊆ parts j) := by
        ext F
        rw [mem_powerset, mem_filter, mem_powerset]
        exact ⟨fun hF => ⟨(hF.trans inter_subset_left).trans (hU i),
          hF.trans inter_subset_left, hF.trans inter_subset_right⟩,
          fun hF => subset_inter hF.2.1 hF.2.2⟩
      rw [h, sum_filter]
      refine sum_congr rfl fun F _ => ?_
      by_cases hi : F ⊆ parts i <;> by_cases hj : F ⊆ parts j <;> simp [hi, hj]

theorem weighted_overlap (parts : I → Finset C) (b : C → ℝ) (a : I → ℝ)
    (hb : ∀ c, 1 ≤ b c) :
    (∑ i, a i)^2 ≤ ∑ i, ∑ j, a i * a j * overlapCost parts b i j := by
  let U := univ.biUnion parts
  have hU : ∀ i, parts i ⊆ U := fun i => subset_biUnion_of_mem parts (mem_univ i)
  calc
    _ ≤ ∑ F ∈ U.powerset,
        (∏ c ∈ F, (b c - 1)) * (∑ i, a i * hit (F ⊆ parts i))^2 := by
      have h := single_le_sum
        (s := U.powerset) (f := fun F =>
          (∏ c ∈ F, (b c - 1)) * (∑ i, a i * hit (F ⊆ parts i))^2)
        (fun F _ => mul_nonneg (prod_nonneg fun c _ => sub_nonneg.mpr (hb c)) (sq_nonneg _))
        (mem_powerset.mpr (empty_subset U))
      simpa using h
    _ = _ := by
      simp only [pow_two, sum_mul_sum]
      simp only [overlap_expansion U parts b hU, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun F _ => ?_
      ring

theorem gram_lift (S : Finset Ω) (w : Ω → ℝ) (a : I → ℝ) (Y : I → Ω → ℝ)
    (parts : I → Finset C) (b : C → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) (hb : ∀ c, 1 ≤ b c) :
    (∑ x ∈ S, w x * (mix a Y x)^2) ≤
      ∑ i, ∑ j, a i * a j *
        ((∑ x ∈ S, w x * (Y i x * Y j x)) * overlapCost parts b i j) := by
  calc
    _ ≤ ∑ x ∈ S, w x *
        (∑ i, ∑ j, (a i * Y i x) * (a j * Y j x) * overlapCost parts b i j) :=
      sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (weighted_overlap parts b (fun i => a i * Y i x) hb) (hw x hx)
    _ = _ := by
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
      ring

theorem eventMass_nonneg (S : Finset Ω) (w : Ω → ℝ) (A : Ω → Prop)
    (hw : ∀ x ∈ S, 0 ≤ w x) : 0 ≤ eventMass S w A :=
  sum_nonneg fun x hx => mul_nonneg (hw x hx) (hit_nonneg _)

/-- Exact signed second moment comparison for arbitrary shared pieces.
See `lem:transfer`. -/
theorem signedTransfer {Ω I C : Type} [Fintype I] (S : Finset Ω)
    (w : Ω → ℝ) (A : Ω → Prop) (a : I → ℝ) (Y : I → Ω → ℝ)
    (parts : I → Finset C) (len : C → ℕ) (price : C → ℝ) (T : ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (ha : ∑ i, a i = 1)
    (hmean : ∀ i, ∑ x ∈ S, w x * Y i x = 1)
    (hjoint : ∀ i j, ∑ x ∈ S, w x * (Y i x * Y j x) = overlapCost parts price i j)
    (hsupp : ∀ x ∈ S, ¬ A x → ∀ i, Y i x = 0)
    (ht : 0 < T) (hprice : ∀ c, 0 < price c * T ^ len c ∧ price c * T ^ len c ≤ 1) :
    1 ≤ eventMass S w A *
      energy a T (fun i j => ∑ c ∈ parts i ∩ parts j, len c) := by
  let b : C → ℝ := fun c => (price c * T ^ len c)⁻¹
  have hb : ∀ c, 1 ≤ b c := fun c =>
    (one_le_inv₀ (hprice c).1).mpr (hprice c).2
  refine (moments_cs S w A a Y hw ha hmean hsupp).trans
    (mul_le_mul_of_nonneg_left ((gram_lift S w a Y parts b hw hb).trans ?_)
      (eventMass_nonneg S w A hw))
  refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  rw [hjoint, overlapCost, overlapCost, ← prod_mul_distrib, ← prod_pow_eq_pow_sum]
  congr 1
  refine prod_congr rfl fun c _ => ?_
  have h : price c ≠ 0 := by
    intro hz
    have h' := (hprice c).1
    rw [hz, zero_mul] at h'
    exact (lt_irrefl _ h')
  unfold b
  field_simp
  rw [← mul_pow, mul_one_div, div_self ht.ne', one_pow]

end StarGap
