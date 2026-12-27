module

public import HakimiBonds.Minimum
public import HakimiBonds.Marks

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



/-- Lower bound on the missing pairs, and the number forced by the two smallest shore sizes. -/
def first (V : Finset ℕ) (d : ℕ → ℕ) (m D : ℕ) : ℕ :=
  max (((∑ x ∈ V, (V.card - 1 - d x)) + 1) / 2)
    (V.card.choose 2 + (D - (V.card - 1)) - m)

def second (V : Finset ℕ) (d : ℕ → ℕ) (m D : ℕ) : ℕ :=
  max (V.filter (fun x => d x + 3 ≤ V.card)).card (2*first V d m D - V.card)

def holes (H : Adj) (V : Finset ℕ) : ℕ := V.card.choose 2 - (support H V).card

variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C E : Finset Pair} {p : Pair}

variable {D : ℕ}

theorem absent_row (hh : Simple H) (hx : x ∈ V) :
    (absent H V x).card + row H V x = V.card-1 := by
  rw [← hh.1.own hx,← card_erase_of_mem hx]
  unfold absent row
  rw [card_filter,← sum_add_distrib]
  calc
    _ = ∑ _y ∈ V.erase x, 1 := by
      apply sum_congr rfl
      intro y _
      have := hh.2 x y
      split <;> omega
    _ = _ := by simp

theorem absent_total (hh : Simple H) (V : Finset ℕ) :
    (∑ x ∈ V, (absent H V x).card) + total H V = 2*V.card.choose 2 := by
  unfold total
  rw [← sum_add_distrib]
  calc
    _ = ∑ _x ∈ V, (V.card-1) := sum_congr rfl (fun x hx => absent_row hh hx)
    _ = _ := by
      have he := Nat.descFactorial_eq_factorial_mul_choose V.card 2
      simp [Nat.descFactorial,Nat.factorial,Nat.mul_comm] at he ⊢
      exact he

theorem holes_total (hh : Simple H) (V : Finset ℕ) :
    ∑ x ∈ V, (absent H V x).card = 2*holes H V := by
  have ht := absent_total hh V
  rw [hh.volume] at ht
  unfold holes
  omega

theorem intervals (hh : Simple H) (hs : ∑ x ∈ V, d x = 2*m) :
    Reserve H V d ↔ ∃ u, m + holes H V = V.card.choose 2 + u ∧
    ∀ x ∈ V, V.card-1 ≤ d x + (absent H V x).card ∧
      d x + (absent H V x).card ≤ V.card-1 + u := by
  have ht := absent_total hh V
  rw [holes_total hh] at ht
  constructor
  · rintro ⟨_,u,hu,h⟩
    refine ⟨u,by omega,?_⟩
    intro x hx
    have := absent_row hh hx
    have := h x hx
    omega
  rintro ⟨u,hu,h⟩
  refine ⟨hh,u,by omega,?_⟩
  intro x hx
  have := absent_row hh hx
  have := h x hx
  omega

theorem reserve_first (h : Reserve H V d) (hs : ∑ x ∈ V, d x = 2*m)
    (hd : ∃ x ∈ V, d x = D) :
    first V d m D ≤ holes H V := by
  obtain ⟨u,hu,hb⟩ := (intervals h.1 hs).mp h
  have ht : ∑ x ∈ V, (V.card-1-d x) ≤ ∑ x ∈ V, (absent H V x).card :=
    sum_le_sum (fun x hx => by have := hb x hx; omega)
  rw [holes_total h.1] at ht
  obtain ⟨x,hx,rfl⟩ := hd
  have := hb x hx
  unfold first
  omega

theorem choose_pair (r : ℕ) : r ≤ r.choose 2 + 1 := by
  cases r with
  | zero => simp
  | succ n =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    omega

theorem reserve_second (h : Reserve H V d) (hs : ∑ x ∈ V, d x = 2*m)
    (hd : ∃ x ∈ V, d x = D) :
    second V d m D ≤ ∑ x ∈ V, (absent H V x).card.choose 2 := by
  have hf := reserve_first h hs hd
  obtain ⟨u,hu,hb⟩ := (intervals h.1 hs).mp h
  unfold second
  apply max_le
  · rw [card_filter]
    apply sum_le_sum
    intro x hx
    split
    · have := hb x hx
      exact (show 1 ≤ Nat.choose 2 2 by decide).trans (Nat.choose_le_choose 2 (by omega))
    exact Nat.zero_le _
  have hl : ∑ x ∈ V, (absent H V x).card ≤
      ∑ x ∈ V, ((absent H V x).card.choose 2 + 1) :=
    sum_le_sum (fun x _ => choose_pair _)
  simp only [holes_total h.1,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one] at hl
  omega

end HakimiBonds
