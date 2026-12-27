module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits


/-- A multiplicity matrix restricted to a finite set of natural labels. -/
abbrev Adj := ℕ → ℕ → ℕ

structure Undirected (A : Adj) : Prop where
  symm : ∀ x y, A x y = A y x
  diag : ∀ x, A x x = 0

def row (A : Adj) (V : Finset ℕ) (x : ℕ) : ℕ := ∑ y ∈ V, A x y

def total (A : Adj) (V : Finset ℕ) : ℕ := ∑ x ∈ V, row A V x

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

def mass (A : Adj) (V : Finset ℕ) := total A V / 2

theorem Undirected.mass_eq (h : Undirected A) (V : Finset ℕ) :
    2 * mass A V = total A V := Nat.mul_div_cancel' (h.even V)

theorem Undirected.cost (h : Undirected A) (hx : x ∈ V) :
    row A V x + mass A (V.erase x) = mass A V := by
  have := h.handshake hx
  have hv := h.mass_eq V
  have hu := h.mass_eq (V.erase x)
  omega

/-- Move to an unused label with one choice per edge copy. -/
def pathsAux (A : Adj) : ℕ → Finset ℕ → ℕ → ℕ → ℕ
  | 0, _, x, y => if x=y then 1 else 0
  | n+1, V, x, y =>
    if x=y then 1 else ∑ i ∈ V.erase x, A x i * pathsAux A n (V.erase x) i y

def paths (A : Adj) (V : Finset ℕ) (x y : ℕ) := pathsAux A V.card V x y

@[simp] theorem paths_refl (A : Adj) (V : Finset ℕ) (x : ℕ) : paths A V x x = 1 := by
  unfold paths
  cases V.card <;> simp [pathsAux]

theorem paths_step (A : Adj) (hx : x ∈ V) (hne : x ≠ y) :
    paths A V x y = ∑ i ∈ V.erase x, A x i * paths A (V.erase x) i y := by
  have hc := card_erase_add_one hx
  unfold paths
  conv_lhs => rw [← hc]
  simp [pathsAux,hne]

theorem paths_zero (hx : x ∈ V) (hne : x ≠ y) (hz : row A V x = 0) :
    paths A V x y = 0 := by
  rw [paths_step A hx hne]
  apply sum_eq_zero
  intro i hi
  have := row_upper (A:=A) (x:=x) (mem_of_mem_erase hi)
  rw [show A x i = 0 by omega, zero_mul]

theorem paths_next (hx : x ∈ V) (hne : x ≠ y) (hp : 0 < paths A V x y) :
    ∃ i ∈ V.erase x, 0 < A x i ∧ 0 < paths A (V.erase x) i y := by
  rw [paths_step A hx hne] at hp
  obtain ⟨i,hi,hp⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hp
  exact ⟨i,hi,Nat.pos_of_mul_pos_right hp,Nat.pos_of_mul_pos_left hp⟩

end HakimiCircuits
