module

public import FiberBound.AxisExample

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Tariff

open Triple

variable {x y z r : Words} {K : Finset Point} {i j : ℕ}
variable {v : Point}

lemma a_zero : 0 ∈ A₀ := by simp [A₀]

@[simp] lemma a_card : A₀.card = 3 := by simp [A₀]

def ht := height false

def lineId (x : Words) := horiz^(-ht x) * x

def lineOf (v : Point) := lineId v.1

def part (K : Finset Point) (z : Words) := K.filter fun v => lineOf v = z

def wide (K : Finset Point) := full A₀ K
def medium (K : Finset Point) := (Axis.starts A₀ K).filter fun x => (slots A₀ K x).card = 2

@[simp] lemma ht_point (x : Words) (i : ℕ) : ht (point x i).1 = ht x + i := by
  simp [ht,point,add_comm]

lemma lineId_shift (u : Words) : lineId (x*u) = lineId (y*u) ↔ lineId x = lineId y := by
  have aux (w : Words) : lineId (w*u) = horiz^(-ht u) * lineId w * u := by
    unfold lineId ht
    rw [height_mul,neg_add_rev,zpow_add]
    simp [mul_assoc]
  simp [aux]

@[simp] lemma line_point (x : Words) (i : ℕ) : lineOf (point x i) = lineId x := by
  rw [lineOf,lineId,ht_point,neg_add,point,zpow_add,zpow_neg,zpow_neg,zpow_natCast]
  simp [lineId,zpow_neg,mul_assoc]

@[simp] lemma in_part : v ∈ part K z ↔ v ∈ K ∧ lineOf v = z := mem_filter

lemma overlaps (h : lineId x = lineId y) : ∃ i j, point x i = point y j := by
  let u := max (ht x) (ht y)
  have aux (w : Words) (hw : ht w ≤ u) :
      (point w (u - ht w).toNat).1 = horiz^u * lineId w := by
    rw [lineId,←mul_assoc,←zpow_add,←sub_eq_add_neg]
    simp [point,←zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hw)]
  refine ⟨(u-ht x).toNat,(u-ht y).toNat,Prod.ext ((aux x (le_max_left _ _)).trans ?_) rfl⟩
  rw [h]
  exact (aux y (le_max_right _ _)).symm

lemma wide_mem : x ∈ wide K ↔ ∀ i ∈ A₀, point x i ∈ K := mem_full a_zero

@[simp] lemma medium_mem : x ∈ medium K ↔ (slots A₀ K x).card = 2 := by
  rw [medium,mem_filter,mem_starts,←card_pos]
  omega

lemma part_slots (K : Finset Point) (x : Words) :
    slots A₀ (part K (lineId x)) x = slots A₀ K x := by
  ext i
  simp

def row (x : Words) := A₀.image (point x)

@[simp] lemma count_row (x : Words) : (row x).card = 3 := by
  rw [row,card_image_of_injective _ (point_inj x),a_card]

lemma row_of_three (h : x ∈ wide K) (hk : K.card = 3) : row x = K := by
  refine eq_of_subset_of_card_le ?_ (by simp [hk])
  exact image_subset_iff.mpr (wide_mem.mp h)

lemma two_points (h : 1 < (slots A₀ K x).card) :
    ∃ i ∈ A₀, ∃ j ∈ A₀, i ≠ j ∧ point x i ∈ K ∧ point x j ∈ K := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp h
  exact ⟨i,(mem_slots.mp hi).1,j,(mem_slots.mp hj).1,
    hij,(mem_slots.mp hi).2,(mem_slots.mp hj).2⟩

lemma same_row (hi : i ∈ A₀) (hj : j ∈ A₀) (hne : i ≠ j)
    (h : point x i ∈ row y) (g : point x j ∈ row y) : x = y := by
  obtain ⟨p,hp,hp'⟩ := mem_image.mp h
  obtain ⟨q,hq,hq'⟩ := mem_image.mp g
  have aux : ∀ t u : ℕ, point y t = point x u → ht y + t = ht x + u := by
    intro t u hh
    simpa using congrArg (fun v => ht v.1) hh
  have h₁ := aux _ _ hp'
  have h₂ := aux _ _ hq'
  simp [A₀] at hi hj hp hq
  have : p = i := by omega
  subst p
  exact mul_left_cancel (congrArg Prod.fst hp'.symm)

lemma slot_row (h : 1 < (slots A₀ K x).card) (hg : K ⊆ row y) : x = y := by
  obtain ⟨i,hi,j,hj,hij,h₁,h₂⟩ := two_points h
  exact same_row hi hj hij (hg h₁) (hg h₂)

lemma wide_card (hx : x ∈ wide K) : (slots A₀ K x).card = 3 :=
  (slots_equal.mpr (wide_mem.mp hx)).trans a_card

lemma broad_eq (h : x ∈ wide K) (hk : K.card = 3) (h' : y ∈ wide K) : y = x :=
  slot_row (by rw [wide_card h']; decide) (row_of_three h hk).ge

lemma special_counts (h : x ∈ wide K) (hk : K.card = 3) :
    (wide K).card = 1 ∧ (medium K).card = 0 := by
  constructor
  · rw [card_eq_one]
    exact ⟨x, ext fun y => by simp only [mem_singleton]; exact ⟨broad_eq h hk,by rintro rfl; exact h⟩⟩
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro y hy
  have h₂ := medium_mem.mp hy
  have he : y=x := slot_row (by omega) (row_of_three h hk).ge
  rw [he,wide_card h] at h₂
  omega

lemma narrow (h : x ∈ medium K) (hk : K.card = 2) : K ⊆ row x := by
  have hm : (slots A₀ K x).image (point x) = K := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun _ hi => (mem_slots.mp hi).2) ?_
    rw [card_image_of_injective _ (point_inj x),hk,medium_mem.mp h]
  exact hm.ge.trans (image_mono _ (filter_subset _ _))

lemma narrow_count (hk : K.card = 2) : (medium K).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  exact slot_row (by rw [medium_mem.mp hx]; decide) (narrow hy hk)

end Tariff

end Axis

end FiberBound
