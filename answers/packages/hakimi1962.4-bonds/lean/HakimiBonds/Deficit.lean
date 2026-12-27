module

public import HakimiBonds.Budget

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C E : Finset Pair} {p : Pair}

variable {D : ℕ}

theorem small_shores (hh : Simple H) (hn : 9 ≤ V.card) :
    2*(3*beta H V + 3*holes H V + (∑ x ∈ V, (absent H V x).card.choose 2) +
        3*(excluded H V 3).card)+6 ≤ 3*2^V.card := by
  have h := exclusions hh.1 (V:=V) (card_pos.mp (by omega)) {1,2,3} (by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    omega)
  simp at h
  have h1 := mark_count hh.1 V 1
  simp only [Nat.choose_one_right,holes_total hh] at h1
  have h2 := mark_count hh.1 V 2
  omega

theorem reserve_loss (h : Reserve H V d) (hs : ∑ x ∈ V, d x = 2*m)
    (hd : ∃ x ∈ V, d x = D) (hn : 7 ≤ V.card) :
    2*(3*beta H V + 3*first V d m D + second V d m D)+6 ≤ 3*2^V.card := by
  have hb := exclusions h.1.1 (V:=V) (card_pos.mp (by omega)) {1,2} (by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    omega)
  simp at hb
  have h1 := mark_count h.1.1 V 1
  simp only [Nat.choose_one_right,holes_total h.1] at h1
  have h2 := mark_count h.1.1 V 2
  have := reserve_first h hs hd
  have := reserve_second h hs hd
  omega

theorem lower_deficit (h : Realizes A V d) (hs : ∑ x ∈ V, d x = 2*m)
    (hd : ∃ x ∈ V, d x = D) (hn : 7 ≤ V.card) :
    3*beta A V + 3*first V d m D + second V d m D ≤ 3*(2^(V.card-1)-1) := by
  obtain ⟨H,hh,hb⟩ := (maximum_test V d (beta A V)).mp ⟨A,h,le_rfl⟩
  have h' := reserve_loss hh hs hd hn
  have he : 2^V.card = 2^(V.card-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ V.card)]
  rw [he] at h'
  omega

end HakimiBonds
