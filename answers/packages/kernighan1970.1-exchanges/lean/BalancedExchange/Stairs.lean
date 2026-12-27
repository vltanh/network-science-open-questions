module

public import BalancedExchange.SharpGap

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [DecidableEq B] [Fintype B] {n : ℕ}
  {f : Fin n → B} {a : Fin (n-1)} {s t : Fin n}

abbrev Lane (n : ℕ) (B : Type) := (B × Fin n) ⊕ Fin (n-1)

def initial : Lane n B → Option B
  | .inl x => some x.1
  | .inr _ => none

def stair (f : Fin n → B) (a : Fin (n-1)) (t : Fin n) : Finset (Lane n B) :=
  univ.filter fun x => (match x with
    | .inl (i,r) => decide (r.val < t.val ∨ (r = t ∧ i ≠ f t))
    | .inr b => decide (b = a)) = true

def stairs (f : Fin n → B) (a : Fin (n-1)) := univ.image (stair f a)

theorem mem_inl {i : B} {r : Fin n} : Sum.inl (i,r) ∈ stair f a t ↔
    r.val < t.val ∨ (r = t ∧ i ≠ f t) := by simp [stair]

theorem mem_inr {b : Fin (n-1)} : Sum.inr b ∈ stair f a t ↔ b = a := by simp [stair]

theorem stair_step (f : Fin n → B) (a : Fin (n-1)) (le : s.val ≤ t.val) :
    stair f a s ⊆ stair f a t := by
  rintro (⟨i,r⟩ | b) h
  · rw [mem_inl] at h ⊢
    rcases le.eq_or_lt with eq | lt
    · rwa [← Fin.ext eq]
    · left
      rcases h with h | ⟨rfl,_⟩ <;> omega
  · rwa [mem_inr, ← mem_inr (f := f) (t := s)]

theorem stairs_lam (f : Fin n → B) (a : Fin (n-1)) : Hierarchy (stairs f a) := by
  intro S hs T ht
  obtain ⟨s, _, rfl⟩ := mem_image.mp hs
  obtain ⟨t, _, rfl⟩ := mem_image.mp ht
  rcases le_total s.val t.val with le | ge
  · exact Or.inl (stair_step f a le)
  · exact Or.inr (Or.inl (stair_step f a ge))

theorem stair_member (f : Fin n → B) (a : Fin (n-1)) (t : Fin n) :
    stair f a t ∈ stairs f a := mem_image_of_mem _ (mem_univ _)

theorem stair_inj (f : Fin n → B) (a : Fin (n-1)) : Function.Injective (stair f a) := by
  have diff {s t : Fin n} (lt : s.val < t.val) (eq : stair f a s = stair f a t) : False := by
    have hit : Sum.inl (f s,s) ∈ stair f a t := mem_inl.mpr (Or.inl lt)
    rw [← eq, mem_inl] at hit
    simp at hit
  intro s t eq
  rcases lt_trichotomy s.val t.val with lt | e | gt
  · exact (diff lt eq).elim
  · exact Fin.ext e
  · exact (diff gt eq.symm).elim

def terminal (a : Fin (n-1)) : Fin n := ⟨n-1, by have := a.isLt; omega⟩

def lastLeaf (f : Fin n → B) (a : Fin (n-1)) : Lane n B :=
  Sum.inl (f (terminal a), terminal a)

theorem last_out (f : Fin n → B) (a : Fin (n-1)) (t : Fin n) :
    lastLeaf f a ∉ stair f a t := by
  rw [lastLeaf, mem_inl]
  have le : t.val ≤ (terminal a).val := by change t.val ≤ n-1; omega
  grind

theorem initial_blank :
    block (initial (n := n) (B := B)) none = univ.image Sum.inr := by
  ext x
  cases x <;> simp [in_block, initial]

theorem initial_row (i : B) :
    block (initial (n := n)) (some i) = univ.image (fun r => Sum.inl (i,r)) := by
  ext x
  rcases x with ⟨j,r⟩ | b
  · simp [in_block, initial, eq_comm]
  · simp [in_block, initial]

theorem initial_reserved (hn : 2 ≤ n) : Reserved (initial (B := B) (n := n)) n := by
  constructor
  · rw [initial_blank, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
    omega
  · intro i
    rw [initial_row, card_image_of_injective _ (by intro r t; simp),
      card_univ, Fintype.card_fin]

end BalancedExchange
