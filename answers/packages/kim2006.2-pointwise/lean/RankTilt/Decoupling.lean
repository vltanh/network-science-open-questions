module

public import RankTilt.BernLinear

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} {p K b c : ℝ} {I J X Y : Finset V}

theorem color_transfer (hp : p ∈ Set.Icc (0:ℝ) 1) (I : Finset V)
    (W : Finset V → Prop) [DecidablePred W] (F : Finset V → ℝ)
    (g : Finset V → Finset V → ℝ) (he : ∀ S, bern (1/2) I (fun J => g J S) = F S)
    (h : ∀ J ⊆ I, bern p I (fun S => if W S then Real.exp (g J S) else 0) ≤ c) :
    bern p I (fun S => if W S then Real.exp (F S) else 0) ≤ c := by
  have hh : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  apply le_trans _ (bern_le hh h)
  rw [bern_swap (1/2) p I I (fun J S => if W S then Real.exp (g J S) else 0)]
  refine bern_mono hp fun S _ => ?_
  by_cases hs : W S
  · simp only [hs,ite_true,←he S]
    exact bern_exp hh I _
  simp [hs,bern_const]

variable [DecidableEq V] {M B : V → V → ℝ}

def matrixRow (B : V → V → ℝ) (J : Finset V) (z : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ J, B i j * z j

def cutForm (B : V → V → ℝ) (p : ℝ) (I J S : Finset V) : ℝ :=
  ∑ i ∈ I \ J, ∑ j ∈ I ∩ J, B i j * bit p S i * bit p S j

theorem cut_as_test (B : V → V → ℝ) (p : ℝ) (I J S : Finset V) :
    cutForm B p I J S = ∑ i ∈ I, ∑ j ∈ I,
      (if i ∉ J ∧ j ∈ J then (1:ℝ) else 0) * (B i j * bit p S i * bit p S j) := by
  rw [cutForm,show I \ J = I.filter (· ∉ J) by ext; simp,
    show I ∩ J = I.filter (· ∈ J) by ext; simp,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J
  · simp [hi]
  simp only [hi,not_false_eq_true,ite_true,sum_filter,true_and]
  exact sum_congr rfl fun j _ => by split <;> simp

theorem cut_average (B : V → V → ℝ) (p b : ℝ) (I S : Finset V) :
    bern (1/2) I (fun J => (4*b)*cutForm B p I J S) = b*quadForm B p I S := by
  simp only [cut_as_test,bern_scale,bern_sum,bern_mul,quadForm,mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  by_cases h : i = j
  · simp [h,bern_const]
  rw [bern_pair hi hj h,ite_eq_right h]
  ring

theorem bit_union_left (p : ℝ) {i : V} (hi : i ∈ J) (hy : Y ⊆ I \ J) :
    bit p (X ∪ Y) i = bit p X i := by
  have h : i ∉ Y := fun h => (mem_sdiff.mp (hy h)).2 hi
  simp [bit,h]

theorem bit_union_right (p : ℝ) {i : V} (hi : i ∈ I \ J) (hx : X ⊆ J) :
    bit p (X ∪ Y) i = bit p Y i := by
  have h : i ∉ X := fun h => (mem_sdiff.mp hi).2 (hx h)
  simp [bit,h]

theorem tame_left (hm : ∀ i j, 0 ≤ M i j) (hj : J ⊆ I) (hy : Y ⊆ I \ J)
    (h : tame M p K I (X ∪ Y)) : tame M p K J X := by
  intro i
  refine le_trans ?_ (h i)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hj
     (fun j _ _ => mul_nonneg (hm i j) (abs_nonneg _)))
  exact (sum_congr rfl fun j hj' => by rw [bit_union_left p hj' hy]).le

theorem tame_right (hm : ∀ i j, 0 ≤ M i j) (hx : X ⊆ J)
    (h : tame M p K I (X ∪ Y)) : tame M p K (I \ J) Y := by
  intro i
  refine le_trans ?_ (h i)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show I \ J ⊆ I from sdiff_subset)
     (fun j _ _ => mul_nonneg (hm i j) (abs_nonneg _)))
  exact (sum_congr rfl fun j hj' => by rw [bit_union_right p hj' hx]).le

theorem cut_value (B : V → V → ℝ) (p b : ℝ) (hj : J ⊆ I) (hx : X ⊆ J)
    (hy : Y ⊆ I \ J) :
    (4*b)*cutForm B p I J (X ∪ Y) =
      ∑ i ∈ I \ J, (4*b*matrixRow B J (bit p X) i) * bit p Y i := by
  rw [cutForm,inter_eq_right.mpr hj,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [matrixRow,mul_sum,mul_sum,sum_mul,bit_union_right p hi hx]
  refine sum_congr rfl fun j hj' => ?_
  rw [bit_union_left p hj' hy]
  ring

/-- After taking the color average, integrate the complementary coordinates with
a linear form. Truncation on the columns suffices to bound its coefficients. -/
theorem cut_bound (hm : ∀ i j, 0 ≤ M i j) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (B : V → V → ℝ) (b : ℝ) (hj : J ⊆ I) (g : Finset V → ℝ)
    (hh : ∀ X ⊆ J, tame M p K J X →
      (∀ i ∈ I \ J, |4*b*matrixRow B J (bit p X) i| ≤ 1) ∧
        2*p*(∑ i ∈ I \ J, (4*b*matrixRow B J (bit p X) i)^2) ≤ g X) :
    bern p I (fun S => if tame M p K I S then Real.exp (4*b*cutForm B p I J S) else 0) ≤
      bern p J (fun X => if tame M p K J X then Real.exp (g X) else 0) := by
  rw [bern_split p hj]
  apply bern_mono hp
  intro X hx
  by_cases ht : tame M p K J X
  · rw [ite_eq_left ht]
    obtain ⟨h₁,h₂⟩ := hh X hx ht
    apply le_trans _ ((bernLinear hp _ _ h₁).trans (Real.exp_le_exp.mpr h₂))
    refine bern_mono hp (fun Y hy => ?_)
    split
    · rw [cut_value B p b hj hx hy]
    exact (Real.exp_pos _).le
  rw [ite_eq_right ht]
  refine bern_le hp fun Y hy => ?_
  rw [ite_eq_right (fun h => ht (tame_left hm hj hy h))]

theorem quad_reduce (hm : ∀ i j, 0 ≤ M i j) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (B : V → V → ℝ) (b : ℝ) (I : Finset V) (g : Finset V → Finset V → ℝ)
    (hc : ∀ J ⊆ I,
      bern p J (fun X => if tame M p K J X then Real.exp (g J X) else 0) ≤ c)
    (hh : ∀ J ⊆ I, ∀ X ⊆ J, tame M p K J X →
      (∀ i ∈ I \ J, |4*b*matrixRow B J (bit p X) i| ≤ 1) ∧
        2*p*(∑ i ∈ I \ J, (4*b*matrixRow B J (bit p X) i)^2) ≤ g J X) :
    bern p I (fun S => if tame M p K I S then Real.exp (b*quadForm B p I S) else 0) ≤ c := by
  apply color_transfer hp I _ _ (fun J S => (4*b)*cutForm B p I J S) (cut_average B p b I)
  exact fun J hj => (cut_bound hm hp B b hj (g J) (hh J hj)).trans (hc J hj)

end RankTilt
