module

public import BalancedExchange.Clients

@[expose] public section
open Finset
namespace BalancedExchange

open Sum
variable {q m n : ℕ} {x y : Layout q m n} {i j : Fin q}

def private_set (m n : ℕ) (i : Fin q) : Finset (Workers q m n) :=
  univ.image fun t : Fin (n-1) => inl (inl (i,t))

theorem private_size (m n : ℕ) (i : Fin q) : #(private_set m n i) = n-1 := by
  rw [private_set, card_image_of_injective _ (by intro a b; simp), card_fin]

theorem separate_first (m n : ℕ) (i : Fin q) :
    block (separate q m n ∘ inl) (inl (first i)) = private_set m n i := by
  ext v
  rcases v with ((⟨j,t⟩ | j) | (⟨j,t⟩ | ⟨j,t⟩)) <;>
    simp [in_block, separate, first, second, private_set, eq_comm]

theorem separate_second (m n : ℕ) (i : Fin q) :
    block (separate q m n ∘ inl) (inl (second i)) =
      insert (inl (inr i)) (tokens m n ((advance q).symm i)) := by
  ext v
  rcases v with ((⟨j,t⟩ | j) | (⟨j,t⟩ | ⟨j,t⟩)) <;>
    simp [in_block, separate, first, second, in_tokens, Equiv.eq_symm_apply]

theorem united_first (m n : ℕ) (i : Fin q) :
    block (united q m n ∘ inl) (inl (first i)) = tokens m n i := by
  ext v
  rcases v with ((⟨j,t⟩ | j) | (⟨j,t⟩ | ⟨j,t⟩)) <;>
    simp [in_block, united, first, second, in_tokens]

theorem united_second (m n : ℕ) (i : Fin q) :
    block (united q m n ∘ inl) (inl (second i)) =
      insert (inl (inr i)) (private_set m n i) := by
  ext v
  rcases v with ((⟨j,t⟩ | j) | (⟨j,t⟩ | ⟨j,t⟩)) <;>
    simp [in_block, united, first, second, private_set, eq_comm]

theorem full_count (x : Layout q m n) (l : RowLabels q m) :
    #(block x l) = #(block (x ∘ inl) l) + #(block (x ∘ inr) l) := by
  rw [← joined_size, split_assignment]

theorem separate_balanced (q m : ℕ) (hn : 2 ≤ n) : Balanced (separate q m n) n := by
  have left (e : Couple q) : block (separate q m n ∘ inr) (inl e) = {e} := by
    ext a; simp [in_block, separate]
  rintro (⟨i, _ | _⟩ | i) <;> rw [full_count]
  · rw [left, card_singleton, separate_first, private_size]
    omega
  · rw [left, card_singleton, separate_second, card_insert_of_notMem (by simp [in_tokens]),
      tokens_size]
    omega
  · rw [separate_row, ordinary_size]
    simp [block, separate]

theorem united_balanced (q m : ℕ) (hn : 2 ≤ n) : Balanced (united q m n) n := by
  have left (i : Fin q) :
      block (united q m n ∘ inr) (inl (first i)) = {first i, second i} := by
    ext ⟨j,t⟩
    cases t <;> simp [in_block, united, first, second]
  rintro (⟨i, _ | _⟩ | i) <;> rw [full_count]
  · rw [left, card_pair (by simp [first, second]), united_first, tokens_size]
    omega
  · rw [united_second, card_insert_of_notMem (by simp [private_set]), private_size]
    simp [block, united, first]
    omega
  · rw [united_row, ordinary_size]
    simp [block, united]

end BalancedExchange
