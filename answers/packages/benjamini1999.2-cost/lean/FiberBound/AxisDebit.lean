module

public import FiberBound.AxisPrice

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Tariff

open Triple

def charge (K : Finset Point) (x : Words) := fee (slots A₀ K x).card
def cost (K : Finset Point) (e : Gate) := charge K e.1

def lines (K : Finset Point) := K.image lineOf

variable {K : Finset Point} {x z : Words}

lemma located (h : x ∈ Axis.starts A₀ K) : lineId x ∈ lines K := by
  obtain ⟨i,hi⟩ := mem_starts.mp h
  exact mem_image.mpr ⟨_,(mem_slots.mp hi).2,line_point x i⟩

lemma part_starts (K : Finset Point) (z : Words) :
    Axis.starts A₀ (part K z) = (Axis.starts A₀ K).filter (fun x => lineId x = z) := by
  ext x
  rw [mem_filter,mem_starts,mem_starts]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨hm,hv⟩ := mem_slots.mp hi
    obtain ⟨hp,hl⟩ := in_part.mp hv
    exact ⟨⟨i,mem_slots.mpr ⟨hm,hp⟩⟩,(line_point _ _).symm.trans hl⟩
  rintro ⟨⟨i,hi⟩,rfl⟩
  exact ⟨i,by rwa [part_slots]⟩

lemma price (K : Finset Point) :
    2*(∑ x ∈ Axis.starts A₀ K, charge K x) =
      52*(wide K).card + 2*(medium K).card := by
  rw [wide,full,medium,card_filter,card_filter,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [charge,fee,a_card]
  split_ifs <;> first | decide | omega

lemma price_sum (K : Finset Point) :
    2*(∑ x ∈ Axis.starts A₀ K, charge K x) =
      ∑ z ∈ lines K, (52*(wide (part K z)).card + 2*(medium (part K z)).card) := by
  rw [←sum_fiberwise_of_maps_to (g:=lineId) (t:=lines K) (fun _ h => located h),mul_sum]
  apply sum_congr rfl
  intro z _
  rw [←price,part_starts]
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [charge,charge,←(mem_filter.mp hx).2,part_slots]

lemma gate_fees (K : Finset Point) (r : Words) :
    ∑ e ∈ gates A₀ K r, (cost K e + cost K (turn e)) ≤
      2*(∑ x ∈ Axis.starts A₀ K, charge K x) := by
  let E := gates A₀ K r
  let D := Axis.starts A₀ K ×ˢ (univ : Finset Bool)
  have hd : Disjoint E (E.image turn) := by
    apply disjoint_left.mpr
    intro e he hh
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hh
    exact (toward_flip _ _).mp (mem_gates.mp he).2 (mem_gates.mp hf).2
  have hD : ∑ e ∈ D, cost K e = 2*(∑ x ∈ Axis.starts A₀ K, charge K x) := by
    rw [sum_product]
    simp [cost,two_mul,sum_add_distrib]
  let U := E ∪ E.image turn
  have hU : ∑ e ∈ U, cost K e = ∑ e ∈ E, (cost K e + cost K (turn e)) := by
    rw [sum_union hd,sum_image turn_inj.injOn,sum_add_distrib]
  have he : ∑ e ∈ D, cost K e = ∑ e ∈ D ∪ U, cost K e := by
    apply sum_subset subset_union_left
    intro e _ hn
    have h : (slots A₀ K e.1).card = 0 := by
      simp [D,mem_starts,←card_pos] at hn
      exact card_eq_zero.mpr hn
    rw [cost,charge,h]
    decide
  rw [←hU,←hD,he]
  exact sum_le_sum_of_subset subset_union_right

lemma gate_bonus (K : Finset Point) (r : Words) :
    ∑ e ∈ gates A₀ K r, supplement (slots A₀ K e.1).card ≤
      ∑ z ∈ lines K, bonus (part K z) := by
  have H : ∀ e ∈ gates A₀ K r, lineId e.1 ∈ lines K :=
    fun _ he => located (mem_starts.mpr (mem_gates.mp he).1)
  rw [←sum_fiberwise_of_maps_to (g:=fun e => lineId e.1) H]
  apply sum_le_sum
  intro z _
  let D := (gates A₀ K r).filter fun e => lineId e.1 = z
  have hc : D.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨he,h₁⟩ := mem_filter.mp he
    obtain ⟨hf,h₂⟩ := mem_filter.mp hf
    obtain ⟨i,j,hh⟩ := overlaps (h₁.trans h₂.symm)
    exact (toward_unique (mem_gates.mp he).2 (mem_gates.mp hf).2 hh).1
  have hh : ∑ _e ∈ D, bonus (part K z) ≤ bonus (part K z) := by
    rw [sum_const,smul_eq_mul]
    simpa only [one_mul] using Nat.mul_le_mul_right (bonus (part K z)) hc
  apply le_trans _ hh
  apply sum_le_sum
  intro e he
  rw [←(mem_filter.mp he).2,←part_slots K]
  exact supplement_le _ _

lemma cost_upper (K : Finset Point) (r : Words) :
    19*edgeCount A₀ K r ≤ ∑ z ∈ lines K,
      (52*(wide (part K z)).card + 2*(medium (part K z)).card + bonus (part K z)) := by
  rw [sum_add_distrib,←price_sum,edgeCount,mul_sum]
  apply le_trans _ (Nat.add_le_add (gate_fees K r) (gate_bonus K r))
  rw [←sum_add_distrib]
  exact sum_le_sum fun e _ => split_price
    ((slots_le _ _ _).trans a_card.le) ((slots_le _ _ _).trans a_card.le)

lemma parts_size (K : Finset Point) :
    (∑ z ∈ lines K, (part K z).card) = K.card := by
  simpa [part] using sum_fiberwise_of_maps_to (t:=lines K) (g:=lineOf) (s:=K)
    (fun _ h => mem_image_of_mem _ h) (fun _ => (1:ℕ))

lemma parts_filter (K : Finset Point) (P : Point → Prop) :
    (∑ z ∈ lines K, ((part K z).filter P).card) = (K.filter P).card := by
  simpa only [part,←card_filter] using sum_fiberwise_of_maps_to (t:=lines K) (g:=lineOf) (s:=K)
    (fun _ h => mem_image_of_mem _ h) (fun v => if P v then (1:ℕ) else 0)

lemma total (C : Point → Finset Point) (hc : cells C) (u : Point) :
    19*edgeCount A₀ (C u) 1 + 15*((C u).filter (witness C)).card ≤
    52*(C u).card + 15*((C u).filter (record C)).card := by
  have h := cost_upper (C u) 1
  apply le_trans (Nat.add_le_add_right h _)
  rw [←parts_filter (C u) (witness C),←parts_filter (C u) (record C),←parts_size (C u)]
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  exact piece C hc u _ ⟨v,in_part.mpr ⟨hv,rfl⟩⟩

end Tariff

end Axis

end FiberBound
