module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds


/-- A multiplicity matrix restricted to a finite set of natural labels. -/
abbrev Adj := ℕ → ℕ → ℕ

structure Undirected (A : Adj) : Prop where
  symm : ∀ x y, A x y = A y x
  diag : ∀ x, A x x = 0

def row (A : Adj) (V : Finset ℕ) (x : ℕ) : ℕ := ∑ y ∈ V, A x y

def total (A : Adj) (V : Finset ℕ) : ℕ := ∑ x ∈ V, row A V x

def plus (A B : Adj) : Adj := fun x y => A x y + B x y

def edge (x y : ℕ) : Adj := fun u v =>
  if (u=x ∧ v=y) ∨ (u=y ∧ v=x) then 1 else 0

def restrict (A : Adj) (U : Finset ℕ) : Adj := fun x y =>
  if x ∈ U ∧ y ∈ U then A x y else 0

def pin (x y z : ℕ) : ℕ := if z=x ∨ z=y then 1 else 0

variable {A B : Adj} {U V W : Finset ℕ} {d f : ℕ → ℕ} {x y m : ℕ}

theorem row_erase (hx : x ∈ V) : row A (V.erase x) y + A y x = row A V y :=
  sum_erase_add V (A y) hx

theorem row_upper (hy : y ∈ V) : A x y ≤ row A V x :=
  single_le_sum (f:=A x) (fun _ _ => Nat.zero_le _) hy

theorem neighbor (h : 0 < row A V x) : ∃ y ∈ V, 0 < A x y :=
  (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h

theorem Undirected.own (h : Undirected A) (hx : x ∈ V) :
    row A (V.erase x) x = row A V x := by
  have ht := row_erase (A:=A) (y:=x) hx
  rwa [h.diag,add_zero] at ht

theorem Undirected.handshake (h : Undirected A) (hx : x ∈ V) :
    total A (V.erase x) + 2*row A V x = total A V := by
  have he : ∑ y ∈ V.erase x, row A V y = total A (V.erase x)+row A V x := by
    rw [← h.own hx]
    unfold total row
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rw [h.symm x]
    exact (row_erase hx).symm
  have ht := sum_erase_add V (row A V) hx
  rw [he] at ht
  unfold total at *
  omega

theorem Undirected.even (h : Undirected A) (V : Finset ℕ) : 2 ∣ total A V := by
  induction V using Finset.induction_on with
  | empty => simp [total]
  | @insert x U hx ih =>
    have hh := h.handshake (mem_insert_self x U)
    rw [erase_insert hx] at hh
    omega

theorem row_plus : row (plus A B) V x = row A V x + row B V x := by
  simp [row,plus,sum_add_distrib]

theorem Undirected.plus (h : Undirected A) (h' : Undirected B) :
    Undirected (HakimiBonds.plus A B) := by
  constructor
  · intro x y
    rw [HakimiBonds.plus,h.symm x,h'.symm x]
    rfl
  intro x
  simp [HakimiBonds.plus,h.diag,h'.diag]

theorem Undirected.restrict (h : Undirected A) (U : Finset ℕ) :
    Undirected (HakimiBonds.restrict A U) := by
  constructor
  · intro x y
    simp only [HakimiBonds.restrict,h.symm x y,and_comm]
  intro x
  simp [HakimiBonds.restrict,h.diag]

theorem edge_ok (h : x ≠ y) : Undirected (edge x y) := by
  constructor
  · intro i j
    unfold edge
    split_ifs <;> tauto
  intro i
  simp only [edge]
  split_ifs <;> grind

theorem edge_row (hx : x ∈ V) (hy : y ∈ V) (z : ℕ) :
    row (edge x y) V z = pin x y z := by
  unfold row
  by_cases h : z=x
  · subst z
    rw [sum_eq_single_of_mem y hy]
    · simp [edge,pin]
    intro b _ hb
    unfold edge
    split_ifs <;> grind
  by_cases h' : z=y
  · subst z
    rw [sum_eq_single_of_mem x hx]
    · simp [edge,pin]
    intro b _ hb
    unfold edge
    split_ifs <;> grind
  rw [sum_eq_zero (fun i _ => by simp [edge,h,h'])]
  simp [pin,h,h']

theorem row_restrict (hu : U ⊆ V) (z : ℕ) :
    row (restrict A U) V z = if z ∈ U then row A U z else 0 := by
  by_cases hz : z ∈ U
  · rw [ite_eq_left hz]
    unfold row
    have he : ∑ i ∈ U, restrict A U z i = ∑ i ∈ V, restrict A U z i :=
      sum_subset hu (fun i _ hi => by simp [restrict,hi])
    rw [← he]
    exact sum_congr rfl (fun i hi => by simp [restrict,hz,hi])
  simp [row,restrict,hz]

theorem pin_sum (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y) :
    ∑ z ∈ V, pin x y z = 2 := by
  have hy' := mem_erase.mpr ⟨hne.symm,hy⟩
  rw [← sum_erase_add _ _ hx,← sum_erase_add _ _ hy']
  have hh : ∑ z ∈ (V.erase x).erase y, pin x y z = 0 := by
    apply sum_eq_zero
    intro z hz
    simp only [mem_erase] at hz
    simp [pin,hz.1,hz.2.1]
  rw [hh]
  simp [pin]

theorem subtract_edge (hm : 0 < m) (hs : ∑ z ∈ V, d z = 2*m)
    (hd : ∀ z ∈ V, d z ≤ m) :
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧
      (∀ z ∈ V, pin x y z ≤ d z) ∧
      ∀ z ∈ V, d z - pin x y z ≤ m-1 := by
  have hn : V.Nonempty := by
    by_contra! h
    simp [h] at hs
    omega
  obtain ⟨x,hx,hmax⟩ := V.exists_max_image d hn
  have hs' := sum_erase_add V d hx
  have hm' := hd x hx
  have hn' : 0 < ∑ z ∈ V.erase x, d z := by omega
  obtain ⟨w,hw,hw'⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hn'
  obtain ⟨y,hy,hy'⟩ := (V.erase x).exists_max_image d ⟨w,hw⟩
  have hp := hw'.trans_le (hy' w hw)
  have hv := mem_of_mem_erase hy
  have hxy := hmax y hv
  refine ⟨x,hx,y,hv,(mem_erase.mp hy).1.symm,?_,?_⟩
  · intro z _
    unfold pin
    split
    · rename_i h
      rcases h with rfl | rfl <;> omega
    omega
  intro z hz
  have hz' := hd z hz
  unfold pin
  split
  · omega
  rename_i h
  have hz'' := mem_erase.mpr ⟨(not_or.mp h).1,hz⟩
  have hl := hy' z hz''
  have hk := sum_erase_add (V.erase x) d hy
  have hb := single_le_sum (f:=d) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨(not_or.mp h).2,hz''⟩)
  omega

theorem matrix_exists {d : ℕ → ℕ} {m : ℕ}
    (hs : ∑ z ∈ V, d z = 2*m) (hd : ∀ z ∈ V, d z ≤ m) :
    ∃ A, Undirected A ∧ ∀ z ∈ V, row A V z = d z := by
  by_cases hm : m=0
  · exact ⟨fun _ _ => 0,⟨fun _ _ => rfl,fun _ => rfl⟩,
      fun z hz => by have := hd z hz; simp [row];omega⟩
  obtain ⟨x,hx,y,hy,hne,hp,he⟩ := subtract_edge (by omega) hs hd
  have ht : ∑ z ∈ V, (d z-pin x y z) = 2*(m-1) := by
    rw [sum_tsub_distrib V hp,hs,pin_sum hx hy hne]
    omega
  obtain ⟨A,hu,hr⟩ := matrix_exists ht he
  refine ⟨plus A (edge x y),hu.plus (edge_ok hne),fun z hz => ?_⟩
  rw [row_plus,hr z hz,edge_row hx hy,Nat.sub_add_cancel (hp z hz)]
termination_by m
decreasing_by omega

end HakimiBonds
