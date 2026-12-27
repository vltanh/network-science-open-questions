module

public import BalancedExchange.LevelCost

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}

def toll (A : Finset V) (u v : V) (M D : ℝ) (x : V) : ℝ :=
  if x = u then M+D else if x = v then M else if x ∈ A then 0 else 2*M

variable {M D : ℝ}

omit [Fintype V] in
theorem toll_range (A : Finset V) (u v x : V) (md : D < M) (nn : 0 ≤ D) :
    0 ≤ toll A u v M D x ∧ toll A u v M D x ≤ 2*M := by
  unfold toll
  split_ifs <;> constructor <;> linarith

omit [Fintype V] in
theorem toll_here (hu : u ∈ A) (hv : v ∉ A) (M D : ℝ) :
    (∑ x ∈ A, toll A u v M D x) = M + D := by
  rw [sum_eq_single_of_mem u hu]
  · simp [toll]
  · intro x h ne
    simp [toll, h, ne, show x ≠ v by grind]

omit [Fintype V] in
theorem toll_there (hu : u ∈ A) (hv : v ∉ A) (M D : ℝ) :
    (∑ x ∈ insert v (A.erase u), toll A u v M D x) = M := by
  rw [sum_insert (by grind)]
  have zero : (∑ x ∈ A.erase u, toll A u v M D x) = 0 := by
    apply sum_eq_zero
    intro x h
    obtain ⟨ne, mem⟩ := mem_erase.mp h
    simp [toll, ne, mem, show x ≠ v by grind]
  rw [zero]
  simp [toll, show v ≠ u by grind]

omit [Fintype V] in
theorem toll_limit (hu : u ∈ A) (hv : v ∉ A) (sz : #T = #A)
    (md : D < M) (nn : 0 ≤ D) (small : (∑ x ∈ T, toll A u v M D x) < 2*M) :
    T = A ∨ T = insert v (A.erase u) := by
  have nonneg (x : V) (_ : x ∈ T) : 0 ≤ toll A u v M D x := (toll_range _ _ _ _ md nn).1
  have sub : T ⊆ insert v A := by
    intro x hx
    by_contra bad
    have le := (single_le_sum nonneg hx).trans_lt small
    simp [toll, show x ≠ u by grind, show x ≠ v by grind, show x ∉ A by grind] at le
  by_cases vt : v ∈ T
  · have ut : u ∉ T := by
      intro ut
      have ne : u ≠ v := by grind
      have le := (sum_le_sum_of_subset_of_nonneg (show ({u,v} : Finset V) ⊆ T by grind)
        (f := toll A u v M D) (fun x hx _ => nonneg x hx)).trans_lt small
      rw [sum_pair ne] at le
      simp only [toll, ite_true, ite_eq_right (Ne.symm ne)] at le
      linarith
    apply Or.inr
    apply eq_of_subset_of_card_le (by grind)
    rw [card_insert_of_notMem (by grind), card_erase_add_one hu, sz]
  · exact Or.inl (eq_of_subset_of_card_le (by grind) sz.ge)

end BalancedExchange
