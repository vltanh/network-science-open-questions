module

public import BalancedExchange.Conditions

@[expose] public section
open Finset
namespace BalancedExchange

open Sum
variable {q m n : ℕ} {x y : Layout q m n} {i j : Fin q}

def mate (e : Couple q) : Couple q := (e.1, !e.2)

def merged (x : Layout q m n) (i : Fin q) : Prop :=
  x (inr (first i)) = x (inr (second i))

def holders (q m n : ℕ) (e : Couple q) : Finset (Workers q m n) :=
  block (separate q m n ∘ inl) (inl e)

/-- Distinct pairs cannot share an exceptional block. A combined
    pair may take only its tokens. Separate exceptions keep their
    original ordinary members. -/
def obeys (x : Layout q m n) : Prop :=
  (∀ e f, x (inr e) = x (inr f) → e.1 = f.1) ∧
  (∀ i v, x (inr (first i)) = x (inl v) → v ∈ private_set m n i ∨ v ∈ tokens m n i) ∧
  (∀ i v, x (inr (second i)) = x (inl v) → v ∉ private_set m n i) ∧
  (∀ e, ∀ v : ↥(holders q m n e),
    x (inr e) ≠ x (inr (mate e)) → x (inl v.val) = x (inr e))

theorem enforce_rules (q m n : ℕ) : Enforced (obeys (q := q) (m := m) (n := n)) := by
  unfold obeys
  refine Enforced.and ?_ (Enforced.and ?_ (Enforced.and ?_ ?_))
  · apply enforce_all
    intro e
    apply enforce_all
    exact fun f => forbid e (inr f) _
  · apply enforce_all
    intro i
    apply enforce_all
    exact fun v => forbid (first i) (inl v) _
  · apply enforce_all
    intro i
    apply enforce_all
    exact fun v => forbid (second i) (inl v) _
  · apply enforce_all
    intro e
    apply enforce_all
    exact fun v => owner_condition e (mate e) v.val

theorem obeys_separate (q m n : ℕ) : obeys (separate q m n) := by
  refine ⟨fun e f h => congrArg Prod.fst (inl.inj h), ?_, ?_, ?_⟩
  · intro i v eq
    left
    rw [← separate_first, in_block]
    exact eq.symm
  · intro i v eq mem
    rw [← separate_first, in_block] at mem
    exact (show (inl (second i) : RowLabels q m) ≠ inl (first i) by
      simp [first, second]) (eq.trans mem)
  · intro e v _
    change (separate q m n ∘ inl) v.val = inl e
    exact in_block.mp v.property

theorem obeys_united (q m n : ℕ) : obeys (united q m n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    simpa [united, first] using h
  · intro i v eq
    right
    rw [← united_first, in_block]
    exact eq.symm
  · intro i v eq h
    have mem : v ∈ tokens m n i := by rw [← united_first, in_block]; exact eq.symm
    obtain ⟨t, rfl⟩ := in_tokens.mp mem
    simp [private_set] at h
  · rintro ⟨i,a⟩ _ ne
    exact (ne rfl).elim

end BalancedExchange
