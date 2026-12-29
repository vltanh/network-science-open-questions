module

public import FiberBound.AxisLines

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Tariff

open Triple

variable {K : Finset Point} {x y : Words} {v : Point} {i : ℕ}

def unionRows (K : Finset Point) := (wide K).biUnion row

def bases (K : Finset Point) := (wide K).image fun x => (x,())

lemma included (hx : x ∈ wide K) (hi : i ∈ A₀) : point x i ∈ unionRows K :=
  mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hi⟩

lemma contains : unionRows K ⊆ K := by
  intro v hv
  obtain ⟨x,hx,hh⟩ := mem_biUnion.mp hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
  exact wide_mem.mp hx _ hi

lemma bases_sub : bases K ⊆ unionRows K := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  simpa only [point_zero] using included hx a_zero

lemma high (h : ∀ y ∈ wide K, ht y ≤ ht x)
    (hi : 0 < i) : point x i ∉ bases K := by
  intro hv
  obtain ⟨y,hy,he⟩ := mem_image.mp hv
  have h₁ : ht y = ht x + i := (congrArg (fun v => ht v.1) he).trans (ht_point _ _)
  have := h y hy
  omega

def extra (K : Finset Point) (x : Words) := insert (point x 1) (insert (point x 3) (bases K))

lemma extra_valid (hx : x ∈ wide K) (h : ∀ y ∈ wide K, ht y ≤ ht x) :
    extra K x ⊆ unionRows K ∧ (extra K x).card = (wide K).card+2 := by
  have h₁ : point x 1 ∉ insert (point x 3) (bases K) := by
    simp only [mem_insert,high h (by decide : 0 < 1),or_false]
    exact (point_inj x).ne (by decide)
  rw [extra,card_insert_of_notMem h₁,card_insert_of_notMem (high h (by decide : 0 < 3))]
  constructor
  · exact insert_subset (included hx (by simp [A₀]))
      (insert_subset (included hx (by simp [A₀])) bases_sub)
  rw [bases,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

lemma union_min (h : (wide K).Nonempty) :
    (wide K).card+2 ≤ (unionRows K).card := by
  obtain ⟨x,hx,h⟩ := exists_max_image (wide K) ht h
  obtain ⟨hs,hc⟩ := extra_valid hx h
  rw [←hc]
  exact card_le_card hs

lemma runner {x y : Words} (hy : y ∈ (wide K).erase x)
    (h₁ : ∀ z ∈ wide K, ht z ≤ ht x) (h₂ : ∀ z ∈ (wide K).erase x, ht z ≤ ht y) :
    ∃ v ∈ unionRows K, v ∉ extra K x := by
  obtain ⟨hne,hy'⟩ := mem_erase.mp hy
  have hlt := h₁ _ hy'
  let i : ℕ := if ht y + 1 = ht x then 3 else 1
  have hi : (ht y : ℤ) < ht y + i ∧ ht y + i ≠ ht x := by unfold i; split <;> omega
  refine ⟨point y i, included hy' (by unfold i; split <;> simp [A₀]),?_⟩
  intro h
  simp only [extra,mem_insert] at h
  rcases h with h | h | h
  · have hh := congrArg (fun v => ht v.1) h
    simp only [ht_point] at hh
    have he : i = 1 := by unfold i; split <;> rename_i hh' <;> simp [i,hh'] at hh <;> omega
    rw [he] at h
    exact hne (mul_left_cancel (congrArg Prod.fst h))
  · have hh := congrArg (fun v => ht v.1) h
    simp only [ht_point] at hh
    have he : i = 3 := by unfold i; split <;> rename_i hh' <;> simp [i,hh'] at hh <;> omega
    rw [he] at h
    exact hne (mul_left_cancel (congrArg Prod.fst h))
  obtain ⟨z,hz,he⟩ := mem_image.mp h
  have he' : ht z = ht y + i := (congrArg (fun v => ht v.1) he).trans (ht_point _ _)
  by_cases hz' : z = x
  · subst z; omega
  have := h₂ z (mem_erase.mpr ⟨hz',hz⟩)
  omega

lemma union_many (h : 1 < (wide K).card) :
    (wide K).card+3 ≤ (unionRows K).card := by
  obtain ⟨x,hx,h₁⟩ := exists_max_image (wide K) ht (card_pos.mp (by omega))
  have he : ((wide K).erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  obtain ⟨y,hy,h₂⟩ := exists_max_image _ ht he
  obtain ⟨v,hm,hn⟩ := runner hy h₁ h₂
  obtain ⟨hs,hc⟩ := extra_valid hx h₁
  have hc' := card_le_card (insert_subset hm hs)
  rwa [card_insert_of_notMem hn,hc] at hc'

lemma visits (K : Finset Point) :
    3*(wide K).card + 2*(medium K).card ≤ 3*K.card := by
  let S := Axis.starts A₀ K
  have upper : (∑ x ∈ S, (slots A₀ K x).card) ≤ 3*K.card := by
    let f : (Σ _ : Words, ℕ) → Point × ℕ := fun e => (point e.1 e.2,e.2)
    have hm : ∀ p ∈ S.sigma (slots A₀ K), f p ∈ K ×ˢ A₀ := by
      intro p hp
      exact mem_product.mpr (mem_slots.mp (mem_sigma.mp hp).2).symm
    have hi : Function.Injective f := by
      rintro ⟨x,i⟩ ⟨y,j⟩ he
      have h : i = j := congrArg Prod.snd he
      subst j
      have h : x = y := mul_left_cancel (congrArg (fun p => p.1.1) he)
      rw [h]
    have hc := card_le_card_of_injOn f (s:= S.sigma (slots A₀ K)) (t:= K ×ˢ A₀) hm hi.injOn
    rwa [card_sigma,card_product,a_card,mul_comm K.card] at hc
  apply le_trans _ upper
  rw [wide,full,medium,card_filter,card_filter,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [a_card]
  split_ifs <;> omega

end Tariff

end Axis

end FiberBound
