module

public import BalancedExchange.Incidences

@[expose] public section
open Finset
namespace BalancedExchange

open Sum

abbrev PairLeaf (q r : ℕ) := Fin q ⊕ (Fin r × Bool)
abbrev PairPlan (q r : ℕ) := PairLeaf q r ⊕ Fin q → Fin q ⊕ Fin r

variable {q r : ℕ} {x y : PairPlan q r}

/-- Each active ordinary vertex is paired with the exceptional
    vertex specified by a permutation. Remaining pairs stay together. -/
def paired (r : ℕ) (σ : Equiv.Perm (Fin q)) : PairPlan q r
  | inr i => inl i
  | inl (inl i) => inl (σ.symm i)
  | inl (inr (i,_)) => inr i

theorem pair_size (r : ℕ) (σ : Equiv.Perm (Fin q)) : Balanced (paired r σ) 2 := by
  rintro (i | i)
  · have eq : block (paired r σ) (inl i) = {inr i, inl (inl (σ i))} := by
      ext v
      rcases v with ((a | ⟨a, t⟩) | a) <;>
        simp [in_block, paired, Equiv.symm_apply_eq]
    rw [eq, card_pair (by simp)]
  · have eq : block (paired r σ) (inr i) = {inl (inr (i,true)), inl (inr (i,false))} := by
      ext v
      rcases v with ((a | ⟨a, t⟩) | a)
      · simp [in_block, paired]
      · cases t <;> simp [in_block, paired]
      · simp [in_block, paired]
    rw [eq, card_pair (by simp)]

def pair_ok (r : ℕ) (i : Fin q) (v : PairLeaf q r ⊕ Fin q) : Prop :=
  v = inr i ∨ v = inl (inl i) ∨ v = inl (inl (advance q i))

theorem paired_zero (r : ℕ) (σ : Equiv.Perm (Fin q))
    (which : ∀ i, σ i = i ∨ σ i = advance q i) :
    violations (pair_ok r) (paired r σ) = 0 := by
  rw [violations_zero]
  rintro i ((a | ⟨a, t⟩) | a) hit
  · simp only [paired, inl.injEq, Equiv.eq_symm_apply] at hit
    rcases which i with h|h <;> unfold pair_ok <;> grind
  · simp [paired] at hit
  · simp [paired] at hit
    simp [pair_ok, hit]

theorem pair_choice (bal : Balanced x 2) (ok : violations (pair_ok r) x = 0) (i : Fin q) :
    x (inr i) = x (inl (inl i)) ∨ x (inr i) = x (inl (inl (advance q i))) := by
  by_contra h
  have sub : block x (x (inr i)) ⊆ {inr i} := by
    intro v hv
    have same := (in_block.mp hv).symm
    rcases (violations_zero _).mp ok i v same with eq|eq|eq <;> grind
  have le := card_le_card sub
  rw [bal, card_singleton] at le
  omega

theorem pair_unique (bal : Balanced x 2) {i : Fin q}
    (next : x (inr i) = x (inl (inl (advance q i)))) :
    block x (x (inr i)) = {inr i, inl (inl (advance q i))} := by
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · simp [insert_subset_iff, in_block, next]
  · rw [bal, card_pair (by simp)]

theorem pair_follow (big : 2 ≤ q) (bal : Balanced x 2)
    (ok : violations (pair_ok r) x = 0) (i : Fin q)
    (next : x (inr i) = x (inl (inl (advance q i)))) :
    ∀ j, x (inr j) = x (inl (inl (advance q j))) := by
  refine cycle_all (P := fun a => x (inr a) = x (inl (inl (advance q a)))) ?_ i next
  intro j h
  refine (pair_choice bal ok _).resolve_left ?_
  intro bad
  have mem : inr (advance q j) ∈ block x (x (inr j)) := in_block.mpr (bad.trans h.symm)
  rw [pair_unique bal h] at mem
  simp [advance_ne big j] at mem

end BalancedExchange
