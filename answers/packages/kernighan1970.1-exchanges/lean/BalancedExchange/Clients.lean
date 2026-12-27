module

public import BalancedExchange.RenameVertices

@[expose] public section
open Finset
namespace BalancedExchange

open Sum

abbrev Couple (q : ℕ) := Fin q × Bool
abbrev RowLabels (q m : ℕ) := Couple q ⊕ Fin m
abbrev Clients (q n : ℕ) := (Fin q × Fin (n-1)) ⊕ Fin q
abbrev Shared (q n : ℕ) := Fin q × Fin (n-2)
abbrev Workers (q m n : ℕ) :=
  Clients q n ⊕ Shared q n ⊕ (Fin m × Fin n)
abbrev Layout (q m n : ℕ) := Workers q m n ⊕ Couple q → RowLabels q m

variable {q m n : ℕ} {x y : Layout q m n} {i j : Fin q}

abbrev first (i : Fin q) : Couple q := (i, false)
abbrev second (i : Fin q) : Couple q := (i, true)

/-- Ordinary members of the forward pair in the merged pattern. -/
def tokens (m n : ℕ) (i : Fin q) : Finset (Workers q m n) :=
  univ.image fun t : Fin (n-2) => inr (inl (i,t))

theorem tokens_size (m n : ℕ) (i : Fin q) : #(tokens m n i) = n-2 := by
  rw [tokens, card_image_of_injective _ (by intro a b; simp), card_fin]

theorem in_tokens {v : Workers q m n} :
    v ∈ tokens m n i ↔ ∃ t : Fin (n-2), v = inr (inl (i,t)) := by
  simp [tokens, eq_comm]

/-- A pair has its own private clients. Its second exception starts
    with the shared clients of the preceding pair. -/
def separate (q m n : ℕ) : Layout q m n
  | inr e => inl e
  | inl (inl (inl (i,_))) => inl (first i)
  | inl (inl (inr i)) => inl (second i)
  | inl (inr (inl (i,_))) => inl (second (advance q i))
  | inl (inr (inr (i,_))) => inr i

/-- The combined pair takes its shared clients. Its private clients
    occupy a full block. -/
def united (q m n : ℕ) : Layout q m n
  | inr (i,_) => inl (first i)
  | inl (inl (inl (i,_))) => inl (second i)
  | inl (inl (inr i)) => inl (second i)
  | inl (inr (inl (i,_))) => inl (first i)
  | inl (inr (inr (i,_))) => inr i

theorem clients_card (q : ℕ) (hn : 1 ≤ n) :
    Fintype.card (Clients q n) = q*n := by
  simp only [Clients, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nth_rw 2 [← Nat.mul_one q]
  rw [← Nat.mul_add, Nat.sub_add_cancel hn]

theorem row_count (q m : ℕ) : Fintype.card (RowLabels q m) = 2*q+m := by
  simp [RowLabels, Couple, Nat.mul_comm]

def ordinary_row (q n : ℕ) (i : Fin m) : Finset (Workers q m n) :=
  univ.image fun t : Fin n => inr (inr (i,t))

theorem ordinary_size (q n : ℕ) (i : Fin m) : #(ordinary_row q n i) = n := by
  rw [ordinary_row, card_image_of_injective _ (by intro a b; simp), card_fin]

theorem separate_row (q n : ℕ) (i : Fin m) :
    block (separate q m n ∘ inl) (inr i) = ordinary_row q n i := by
  ext v
  rcases v with ((⟨j,t⟩ | j) | (⟨j,t⟩ | ⟨j,t⟩)) <;>
    simp [in_block, separate, ordinary_row, eq_comm]

theorem united_row (q n : ℕ) (i : Fin m) :
    block (united q m n ∘ inl) (inr i) = ordinary_row q n i := by
  ext v
  rcases v with ((⟨j,t⟩ | j) | (⟨j,t⟩ | ⟨j,t⟩)) <;>
    simp [in_block, united, ordinary_row, eq_comm]

end BalancedExchange
