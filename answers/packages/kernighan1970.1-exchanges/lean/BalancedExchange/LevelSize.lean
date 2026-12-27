module

public import BalancedExchange.Nested

@[expose] public section
open Finset
namespace BalancedExchange

open Sum
variable {q m n h p t : ℕ} {hm : 0 < m} {x : Layout q m n}

theorem row_card {i : Fin m} (ht : t < n) :
    #(level q n hm p t ∩ ordinary_row q n i) = rowLength hm p t i := by
  have len : rowLength hm p t i ≤ n := by unfold rowLength; split <;> omega
  symm
  rw [← card_fin (rowLength hm p t i)]
  refine card_bij (fun a _ => inr (inr (i, (⟨a.val, by omega⟩ : Fin n)))) ?_ ?_ ?_
  · intro a _
    refine mem_inter.mpr ⟨in_level.mpr a.isLt, ?_⟩
    exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
  · intro a _ b _ eq
    simp only [inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at eq
    exact Fin.ext eq.2
  · intro v hv
    obtain ⟨inS, inR⟩ := mem_inter.mp hv
    obtain ⟨a, _, rfl⟩ := mem_image.mp inR
    exact ⟨⟨a.val, in_level.mp inS⟩, mem_univ _, rfl⟩

theorem rows_fit (ht : h < n) : EvenRows (levelsOf q n hm p h) := by
  intro S hs i j
  obtain ⟨t, mem, rfl⟩ := mem_image.mp hs
  have less : t < n := by rw [mem_range] at mem; omega
  rw [row_card less, row_card less, rowLength, rowLength]
  split_ifs <;> omega

theorem row_budget (cap : 2*p ≤ m) (t : ℕ) :
    (∑ i, rowLength hm p t i) + p = m*(t+1) := by
  have count : ∑ i, (if i ∈ band hm p t then 1 else 0 : ℕ) = p := by
    rw [← card_filter, show (univ.filter fun i => i ∈ band hm p t) = band hm p t by ext; simp,
      band_size cap]
  conv => lhs; rhs; rw [← count]
  rw [← sum_add_distrib]
  have eq (i : Fin m) :
      rowLength hm p t i + (if i ∈ band hm p t then 1 else 0 : ℕ) = t+1 := by
    unfold rowLength
    split <;> simp
  simp only [eq, sum_const, card_fin, smul_eq_mul]

theorem below_size {a : ℕ} (le : a ≤ n) :
    #((univ : Finset (Fin n)).filter fun i => i.val < a) = a := by
  symm
  conv => lhs; rw [← card_fin a]
  refine card_bij (fun i _ => (⟨i.val, by omega⟩ : Fin n)) ?_ ?_ ?_
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _, i.isLt⟩
  · intro i _ j _ eq
    exact Fin.ext (Fin.mk.inj eq)
  · intro j hj
    exact ⟨⟨j.val, (mem_filter.mp hj).2⟩, mem_univ _, rfl⟩

/-- A short row gives up one position for a private client.
    See `lem:level-size`. -/
theorem level_size (cap : 2*p ≤ m) (ht : t < n) (room : q*(t+1)+p ≤ q*n) :
    #(level q n hm p t) = (m+q)*(t+1) := by
  have fits : q*(t+1)+p ≤ Fintype.card (Clients q n) := by
    rwa [clients_card q (by omega)]
  rw [level, card_disjSum, card_disjSum, card_empty, zero_add, segment_size _ fits,
    card_filter, Fintype.sum_prod_type]
  have reduce (i : Fin m) :
      (∑ a : Fin n, if a.val < rowLength hm p t i then 1 else 0 : ℕ) = rowLength hm p t i := by
    rw [← card_filter, below_size (by unfold rowLength; split <;> omega)]
  simp only [reduce]
  rw [Nat.add_mul]
  have := row_budget (hm := hm) cap t
  omega

end BalancedExchange
