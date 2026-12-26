module

public import IsomerDelay.Loose

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

variable [Fintype V] [DecidableEq V] {m : ℕ} {r : V → ℕ}

theorem graph_budget (v : Valid X) :
    ∃ m, mass X = 2*m ∧ ∀ a, degree X a ≤ m := by
  induction w : mass X using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      have eq := no_edges hn
      exact ⟨0, hn, by simp [eq, degree]⟩
    obtain ⟨a,b,F,ne,vf,rfl⟩ := peel v (by omega)
    simp only [mass_add, edge_mass] at w
    obtain ⟨k,hk,cap⟩ := ih (mass F) (by omega) vf rfl
    refine ⟨k+1, by omega, ?_⟩
    intro i
    have := cap i
    rw [degree_add, edge_degree]
    by_cases ia : i = a
    · subst i
      simp [ne, this]
    · simp [ia]
      split <;> omega

private theorem ends (total : ∑ i, r i = 2 * (m+1)) (cap : ∀ a, r a ≤ m+1) :
    ∃ a b, a ≠ b ∧ 0 < r a ∧ 0 < r b ∧ ∀ i, i ≠ a → i ≠ b → r i ≤ m := by
  have live : ∃ a, 0 < r a := by
    by_contra! h
    have all : ∀ i, r i = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
    simp [all] at total
  obtain ⟨z,hz⟩ := live
  obtain ⟨a,ha,ma⟩ := exists_max_image univ r ⟨z, mem_univ _⟩
  have pa := hz.trans_le (ma z (mem_univ _))
  have outside := sum_erase_add univ r ha
  have more : ∃ i ∈ univ.erase a, 0 < r i := by
    by_contra! h
    have empty : ∑ i ∈ univ.erase a, r i = 0 :=
      sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (h i hi)
    have := cap a
    omega
  obtain ⟨u, hu, pos⟩ := more
  obtain ⟨b,hb,mb⟩ := exists_max_image (univ.erase a) r ⟨u, hu⟩
  refine ⟨a,b,Ne.symm (mem_erase.mp hb).1,pa,pos.trans_le (mb u hu),?_⟩
  intro i ia ib
  have h := sum_erase_add (univ.erase a) r hb
  have mi : i ∈ univ.erase a := mem_erase.mpr ⟨ia,mem_univ _⟩
  have below : r i ≤ ∑ j ∈ (univ.erase a).erase b, r j :=
    single_le_sum (by simp) (mem_erase.mpr ⟨ib,mi⟩)
  have m1 := ma i (mem_univ _)
  have m2 := mb i mi
  omega

/-- Realizability with zeros allowed. -/
theorem realize (total : ∑ i, r i = 2*m) (cap : ∀ a, r a ≤ m) :
    ∃ F, Valid F ∧ degree F = r := by
  induction m generalizing r with
  | zero =>
    refine ⟨0,Valid.zero,?_⟩
    funext i
    exact (show degree (0 : Graph V) i = 0 by simp [degree]).trans
      (Nat.eq_zero_of_le_zero (cap i)).symm
  | succ m ih =>
    obtain ⟨a,b,ne,pa,pb,other⟩ := ends total cap
    let r' i := r i - degree (edge a b) i
    have eq (i) : r' i + degree (edge a b) i = r i := by
      apply Nat.sub_add_cancel
      rw [edge_degree]
      by_cases ia : i = a
      · subst i
        simp [ne]
        omega
      · simp [ia]
        split
        · subst i; exact pb
        · exact Nat.zero_le _
    have sum : (∑ i, r' i) + (∑ i, degree (edge a b) i) = ∑ i, r i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => eq i
    rw [← mass, edge_mass, total] at sum
    have bound (i : V) : r' i ≤ m := by
      by_cases ia : i = a
      · subst i
        have := cap a
        simp [r', ne]
        omega
      by_cases ib : i = b
      · subst i
        have := cap b
        simp [r', ia]
        omega
      exact (Nat.sub_le _ _).trans (other i ia ib)
    obtain ⟨F,v,dg⟩ := ih (by omega : ∑ i, r' i = 2*m) bound
    exact ⟨F + edge a b, v.add (edge_ok ne), by funext i; rw [degree_add, dg, eq]⟩

end IsomerDelay
