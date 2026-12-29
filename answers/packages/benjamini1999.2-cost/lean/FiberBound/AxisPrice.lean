module

public import FiberBound.AxisWitness

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Tariff

open Triple

def fee (s : ℕ) : ℕ := if s=3 then 26 else if s=2 then 1 else 0

def supplement (s : ℕ) : ℕ := if s=3 then 119 else if s=2 then 87 else if s=1 then 37 else 0

def bonus (K : Finset Point) : ℕ :=
  if (wide K).Nonempty then 119 else if (medium K).Nonempty then 87 else 37

lemma split_price {s r : ℕ} (hs : s ≤ 3) (hr : r ≤ 3) :
    19*(s*r) ≤ fee s + fee r + supplement s := by
  interval_cases s <;> interval_cases r <;> decide

lemma supplement_le (K : Finset Point) (x : Words) :
    supplement (slots A₀ K x).card ≤ bonus K := by
  unfold supplement bonus
  by_cases h : (slots A₀ K x).card=3
  · have hh : (wide K).Nonempty :=
      ⟨x,wide_mem.mpr (slots_equal.mp (h.trans a_card.symm))⟩
    rw [ite_eq_left hh,ite_eq_left h]
  rw [ite_eq_right h]
  by_cases h₂ : (slots A₀ K x).card=2
  · have hh : (medium K).Nonempty := ⟨x,medium_mem.mpr h₂⟩
    rw [ite_eq_left hh,ite_eq_left h₂]
    split <;> decide
  rw [ite_eq_right h₂]
  split_ifs <;> decide

lemma piece (C : Point → Finset Point) (hc : cells C) (u : Point) (z : Words)
    (hp : (part (C u) z).Nonempty) :
    let K := part (C u) z
    52*(wide K).card+2*(medium K).card + bonus K + 15*(K.filter (witness C)).card ≤
      52*K.card + 15*(K.filter (record C)).card := by
  intro K
  change K.Nonempty at hp
  have hk := card_pos.mpr hp
  have hs : K ⊆ C u := filter_subset _ _
  have hv := visits K
  rw [bonus]
  by_cases hm : (wide K).Nonempty
  · rw [ite_eq_left hm]
    have h₁ := cap hc hs hm
    have h₂ := card_pos.mpr hm
    by_cases h₃ : K.card = 3
    · obtain ⟨x,hx⟩ := hm
      obtain ⟨hF,hG⟩ := special_counts hx h₃
      have he : 1 ≤ (K.filter (record C)).card := exists_record hc h₃ ⟨x,hx⟩
      omega
    by_cases h₄ : 1 < (wide K).card
    · have h₅ := le_trans (union_many h₄) (card_le_card contains)
      omega
    omega
  rw [ite_eq_right hm]
  rw [←card_pos] at hm
  have hw := card_filter_le K (witness C)
  by_cases hg : (medium K).Nonempty
  · rw [ite_eq_left hg]
    have h₂ := card_pos.mpr hg
    have h₃ : 2 ≤ K.card := by
      obtain ⟨x,hx⟩ := hg
      obtain ⟨i,_,j,_,hij,h₁,h₂⟩ := two_points
        (show 1 < (slots A₀ K x).card by rw [medium_mem.mp hx]; decide)
      exact one_lt_card.mpr ⟨_,h₁,_,h₂,(point_inj x).ne hij⟩
    by_cases h₄ : K.card=2
    · have := narrow_count h₄
      have := cap_two hc h₄ hg
      omega
    omega
  rw [ite_eq_right hg]
  rw [←card_pos] at hg
  omega

end Tariff

end Axis

end FiberBound
