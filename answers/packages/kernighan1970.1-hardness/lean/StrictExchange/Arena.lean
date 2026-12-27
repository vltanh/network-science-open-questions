module

public import StrictExchange.Cycle

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}

abbrev size (V : Type) [Fintype V] := Fintype.card V
abbrev Player (V : Type) (k : ℕ) := Fin k × V
abbrev Index (V : Type) [Fintype V] := Fin (15 * size V)
abbrev Anchor (V : Type) [Fintype V] (k : ℕ) := Fin k × Index V
abbrev Plan (V : Type) [Fintype V] (k : ℕ) := Board V k → Fin k

def home : Plan V k := Sum.elim Prod.fst Prod.fst

@[simp] theorem home_left (u : Player V k) : home (inl u) = u.1 := rfl

@[simp] theorem home_right (u : Anchor V k) : (home (V := V)) (inr u) = u.1 := rfl

theorem load_parts (y : Plan V k) (i : Fin k) : load y i =
    ∑ j, (∑ v : V, bit (y (inl (j,v)) = i)) +
    ∑ j, (∑ a : Index V, bit (y (inr (j,a)) = i)) := by
  simp only [load, Fintype.sum_sum_type, Fintype.sum_prod_type]

theorem home_balanced : Balanced (home (V := V) (k := k)) (16 * size V) := by
  intro i
  rw [load_parts]
  simp [Index, size, ← sum_mul, mul_comm _ (bit _)]
  ring

/-- Data needed to specify the edge set and the intended improvements. -/
structure Design (V : Type) [Fintype V] (k h : ℕ) where
  H : SimpleGraph V
  root : Fin k
  many : 2 ≤ k
  large : 3 ≤ h
  room : h ≤ size V
  fill : Finset V
  full : #fill = h
  mark : V
  marked : mark ∈ fill

namespace Design

variable (R : Design V k h)

abbrev second := advance k R.root

def degree (v : V) : ℕ := #(univ.filter (R.H.Adj v))

def eligible (u : Player V k) : Prop := u.1 = R.root ∨ u.2 ∈ R.fill

def special : Player V k := (R.second, R.mark)

def border (u : Player V k) : ℕ :=
  if u.1 = R.root then size V + 3 + R.degree u.2 - h
  else if u.2 ∈ R.fill then size V + 2 + (if u = R.special then 1 else 0)
  else 0

def incidence (u : Player V k) (a : Anchor V k) : Prop :=
  (a.1 = u.1 ∧ a.2.val < size V + 2) ∨
  (a.1 = advance k u.1 ∧ a.2.val < R.border u)

/-- The graph H occurs on the movers of the root block. -/
def link : Board V k → Board V k → Prop
  | inl u, inl v => u.1 = R.root ∧ v.1 = R.root ∧ R.H.Adj u.2 v.2
  | inl u, inr a => R.incidence u a
  | inr a, inl u => R.incidence u a
  | inr a, inr b => a.1 = b.1 ∧ a.2 ≠ b.2

def graph : SimpleGraph (Board V k) where
  Adj := R.link
  symm := ⟨by
    intro u v
    cases u with
    | inl u =>
      cases v with
      | inl v => exact fun ⟨l,r,a⟩ => ⟨r,l,a.symm⟩
      | inr => exact id
    | inr a =>
      cases v with
      | inl => exact id
      | inr => exact fun ⟨e, ne⟩ => ⟨e.symm,Ne.symm ne⟩⟩
  loopless := ⟨by intro u; cases u <;> simp [link]⟩

def pick (S : Finset V) (i : Fin k) := if i = R.root then S else R.fill

def route (S : Finset V) : Plan V k
  | inl (i,v) => if v ∈ R.pick S i then advance k i else i
  | inr a => a.1

theorem second_ne : R.second ≠ R.root := advance_ne R.many _

include R in
theorem big : 3 ≤ size V := R.large.trans R.room

include R in
theorem cap : size V + 2 ≤ 15 * size V := by have := R.big; omega

theorem degree_le (v : V) : R.degree v ≤ size V := card_le_univ _

theorem border_le (u : Player V k) : R.border u ≤ 15 * size V := by
  have := R.big
  have := R.degree_le u.2
  unfold border
  split_ifs <;> omega

theorem border_pos (u : Player V k) : 0 < R.border u ↔ R.eligible u := by
  have := R.room
  unfold border eligible
  split_ifs <;> first | omega | simp_all

end Design

end StrictExchange
end
