module

public import HakimiBonds.Tight

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C E : Finset Pair} {p : Pair}

variable {D u : ℕ}

theorem covered (hh : Simple H)
    (hc : ∀ x ∈ V, ∀ y ∈ V, 0 < omitted H x y →
      row H V x = d x ∨ row H V y = d y) :
    holes H V ≤ ∑ i ∈ V, (V.card-1-d i) := by
  let f := fun x y => if row H V x = d x then omitted H x y else 0
  have he : ∑ x ∈ V, ∑ y ∈ V, f x y ≤ ∑ x ∈ V, (V.card-1-d x) := by
    apply sum_le_sum
    intro x hx
    by_cases h : row H V x = d x
    · have hi : ∑ y ∈ V, f x y = (absent H V x).card := by
        simp only [f,ite_eq_left h]
        exact omitted_row ..
      rw [hi]
      have := absent_row hh hx
      omega
    simp [f,h]
  have ht : total (omitted H) V ≤ ∑ x ∈ V, ∑ y ∈ V, (f x y + f y x) := by
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    have := hc x hx y hy
    have := (omitted_ok hh).1.symm x y
    unfold f
    split_ifs <;> omega
  simp only [total,omitted_row,holes_total hh,sum_add_distrib] at ht
  rw [sum_comm (s:=V) (t:=V) (f:=fun x y => f y x)] at ht
  omega

theorem cap (h : MaximalReserve H V d) (hs : ∑ x ∈ V, d x = 2*m)
    (hd : ∀ x ∈ V, d x ≤ D) :
    holes H V ≤ 3*first V d m D := by
  obtain ⟨u,ht,hb⟩ := h.1.2
  have hh := h.1.1
  have hl := absent_total hh V
  rw [holes_total hh] at hl
  have hL : ∑ x ∈ V, (V.card-1-d x) ≤ 2*first V d m D := by
    unfold first
    omega
  by_contra! hn
  have hu : 0 < u := by unfold first at hn; omega
  by_cases hc : ∀ x ∈ V, ∀ y ∈ V, 0 < omitted H x y →
      row H V x = d x ∨ row H V y = d y
  · have := covered hh hc
    omega
  push Not at hc
  obtain ⟨i,hi,j,hj,he,hei,hej⟩ := hc
  have := hb i hi
  have := hb j hj
  obtain ⟨x,hx,hi',hj',htx⟩ := tight_witness h ht hb hu hi hj he (by omega) (by omega)
  have hcap : ∀ z ∈ V, d z = row H V z + u →
      holes H V ≤ (absent H V z).card + first V d m D := by
    intro z hz htz
    have := absent_row hh hz
    have := hd z hz
    unfold first
    omega
  have hcx := hcap x hx htx
  have hpos : 0 < first V d m D := by
    have ho := (omitted_ok hh).1
    have hr := ho.handshake hx
    have hi'' := mem_erase.mpr ⟨hi'.symm,hi⟩
    have hj'' := mem_erase.mpr ⟨hj'.symm,hj⟩
    have hp := ho.handshake hi''
    have hw := row_upper (A:=omitted H) (x:=i) hj''
    have hg : total (omitted H) V = 2*holes H V := by
      simp only [total,omitted_row,holes_total hh]
    rw [omitted_row, hg] at hr
    omega
  have hx' : row H V x < d x := by omega
  have hi' : ∀ y ∈ V, 0 < omitted H x y → row H V y = d y := by
    intro y hy he'
    by_contra hne
    have := hb y hy
    obtain ⟨z,hz,hnz,_,htz⟩ := tight_witness h ht hb hu hx hy he' hx' (by omega)
    have hp := hcap z hz htz
    have := pair_cap hh hx hz hnz.symm
    omega
  have hx'' : (absent H V x).card ≤ ∑ i ∈ V, (V.card-1-d i) := by
    rw [← omitted_row]
    apply sum_le_sum
    intro y hy
    by_cases he' : 0 < omitted H x y
    · have := hi' y hy he'
      have hoo := (omitted_ok hh).1.symm x y
      have hor := row_upper (A:=omitted H) (x:=y) hx
      rw [omitted_row] at hor
      have := absent_row hh hy
      omega
    omega
  omega

end HakimiBonds
