module

public import BalancedExchange.PairRules

@[expose] public section
open Finset
namespace BalancedExchange

open Sum
variable {q m n : ℕ} {x y : Layout q m n} {i j : Fin q}

theorem merge_block (ok : obeys x) (bal : Balanced x n) (bond : merged x i) :
    block (x ∘ inl) (x (inr (first i))) = tokens m n i := by
  have pair : block (x ∘ inr) (x (inr (first i))) = {first i, second i} := by
    ext ⟨j,b⟩
    rw [in_block, Function.comp_apply]
    constructor
    · intro h
      obtain rfl : j = i := ok.1 _ _ h
      cases b <;> simp [first, second]
    · intro h
      rcases mem_insert.mp h with e | e
      · exact congrArg (fun a => x (inr a)) e
      rw [mem_singleton.mp e]
      exact bond.symm
  have ct := bal (x (inr (first i)))
  rw [full_count, pair, card_pair (by simp [first, second])] at ct
  refine eq_of_subset_of_card_le ?_ (by rw [tokens_size]; omega)
  intro v hv
  have eq : x (inr (first i)) = x (inl v) := (in_block.mp hv).symm
  exact (ok.2.1 i v eq).resolve_left (ok.2.2.1 i v (bond.symm.trans eq))

theorem client_of_next (t : Fin (n-2)) (i : Fin q) :
    (inr (inl (i,t)) : Workers q m n) ∈ holders q m n (second (advance q i)) :=
  in_block.mpr rfl

/-- Taking tokens forces the next pair to merge. See `lem:cascade`. -/
theorem cascade (hn : 3 ≤ n) (ok : obeys x) (bal : Balanced x n) (bond : merged x i) :
    ∀ j, merged x j := by
  refine cycle_all (P := merged x) ?_ i bond
  intro a h
  by_cases step : advance q a = a
  · rwa [step]
  by_contra no
  let t : Fin (n-2) := ⟨0, by omega⟩
  have own := ok.2.2.2 _ ⟨_, client_of_next t a⟩
    (show x (inr (second (advance q a))) ≠ x (inr (mate (second (advance q a)))) from
      Ne.symm no)
  have mem : inr (inl (a,t)) ∈ block (x ∘ inl) (x (inr (first a))) := by
    rw [merge_block ok bal h, in_tokens]
    exact ⟨t, rfl⟩
  rw [in_block] at mem
  have together : x (inr (second (advance q a))) = x (inr (first a)) :=
    own.symm.trans mem
  exact step (ok.1 _ _ together)

theorem separate_inj (ok : obeys x) (single : ∀ i, ¬merged x i) :
    Function.Injective (x ∘ inr) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have same : i = j := ok.1 _ _ eq
  subst j
  cases a <;> cases b
  · rfl
  · exact (single i eq).elim
  · exact (single i eq.symm).elim
  · rfl

theorem single_holders (hn : 2 ≤ n) (ok : obeys x) (bal : Balanced x n)
    (single : ∀ i, ¬merged x i) (e : Couple q) :
    block (x ∘ inl) (x (inr e)) = holders q m n e := by
  let p := separate q m n
  have old := separate_balanced q m hn (inl e)
  rw [full_count, show block (p ∘ inr) (inl e) = {e} by ext; simp [p, in_block, separate],
    card_singleton] at old
  have ct := bal (x (inr e))
  have one : block (x ∘ inr) (x (inr e)) = {e} := by
    ext f
    change f ∈ block (x ∘ inr) ((x ∘ inr) e) ↔ _
    rw [in_block, mem_singleton, (separate_inj ok single).eq_iff]
  rw [full_count, one, card_singleton] at ct
  symm
  refine eq_of_subset_of_card_le ?_ (by unfold holders; omega)
  intro v hv
  have ne : x (inr e) ≠ x (inr (mate e)) := fun eq => by
    have := separate_inj ok single (show (x ∘ inr) e = (x ∘ inr) (mate e) from eq)
    exact (show e ≠ mate e by rcases e with ⟨i,_|_⟩ <;> simp [mate]) this
  exact in_block.mpr (ok.2.2.2 e ⟨v, hv⟩ ne)

end BalancedExchange
