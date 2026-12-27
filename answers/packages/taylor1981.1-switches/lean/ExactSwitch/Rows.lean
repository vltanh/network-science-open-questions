module

public import ExactSwitch.Move

@[expose] public section
open Finset

namespace ExactSwitch

variable {V : Type} [Fintype V] [DecidableEq V] {G H : Graph V} {l : Bool} {k : ℕ}

/-- The realizations at order k + 2 with the given degree bound. -/
structure Thin (k : ℕ) (G : Graph V) : Prop where
  card : Fintype.card V = k + 2
  valid : Valid false G
  missing : Missing G
  zeros : MatchingZeros G
  bound : ∀ i, degree G i ≤ k + 1

def holes (G : Graph V) (i : V) : Finset V := univ.filter (fun j ↦ i ≠ j ∧ G i j = 0)

def excess (G : Graph V) (i j : V) : ℕ := if i = j then G i j else G i j - 1

def Simple (G : Graph V) : Prop := ∀ i j, G i j ≤ 1

theorem row_account (G : Graph V) (i : V) :
    degree G i + #(holes G i) + 1 = Fintype.card V + ∑ j, excess G i j := by
  have diag : (∑ j : V, if i = j then 1 else 0) = 1 := by simp
  have ones : (∑ _j : V, (1 : ℕ)) = Fintype.card V := by simp
  rw [degree, holes, card_filter, ← diag, ← ones, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold excess
  split_ifs <;> grind

theorem MatchingZeros.card (z : MatchingZeros G) (i : V) : #(holes G i) ≤ 1 := by
  apply card_le_one.mpr
  intro j hj t ht
  simp [holes] at hj ht
  exact z i j t hj.1 ht.1 hj.2 ht.2

theorem holes_pos_iff (G : Graph V) (i : V) :
    0 < #(holes G i) ↔ ∃ j, i ≠ j ∧ G i j = 0 := by
  simp [card_pos, holes, Finset.Nonempty]

private lemma budget {i : V} (n : Fintype.card V = k + 2) (b : degree G i ≤ k + 1) :
    (∑ j, excess G i j) ≤ #(holes G i) := by
  have := row_account G i
  omega

theorem thin_of (hn : Fintype.card V = k + 2) (g : Valid l G) (eg : Exact G k)
    (hu : ∀ i, degree G i ≤ k + 1) : Thin k G := by
  obtain ⟨m,z⟩ := (tightOrder g hn).mp eg
  refine ⟨hn,⟨g.symm,?_⟩,m,z,hu⟩
  intro i
  change G i i = 0
  have h := single_le_sum (s := univ) (f := excess G i) (fun j _ ↦ Nat.zero_le _) (mem_univ i)
  have u := budget hn (hu i)
  have r := z.card i
  simp [excess] at h u
  have d := g.diag i
  split at d
  · obtain ⟨m, e⟩ := d
    omega
  · exact d

omit [DecidableEq V] in
theorem Thin.exactly (g : Thin k G) : Exact G k :=
  (tightOrder g.valid g.card).mpr ⟨g.missing, g.zeros⟩

omit [DecidableEq V] in
theorem Thin.diag (g : Thin k G) (i : V) : G i i = 0 := g.valid.diag i

omit [DecidableEq V] in
theorem Thin.symm (g : Thin k G) (i j : V) : G i j = G j i := g.valid.symm i j

theorem Thin.budget (g : Thin k G) (i : V) : (∑ j, excess G i j) ≤ #(holes G i) :=
  ExactSwitch.budget g.card (g.bound i)

theorem Thin.gain (g : Thin k G) (i j : V) : G i j ≤ 1 + #(holes G i) := by
  have b := g.budget i
  have h := single_le_sum (s := univ) (f := excess G i) (fun j _ ↦ Nat.zero_le _) (mem_univ j)
  have r : excess G i j ≤ #(holes G i) := h.trans b
  unfold excess at r
  split at r <;> omega

theorem Thin.le_two (g : Thin k G) (i j : V) : G i j ≤ 2 := by
  have := g.gain i j
  have := g.zeros.card i
  omega

theorem Thin.partner (g : Thin k G) {i j : V} (d : G i j = 2) :
    ∃ t, i ≠ t ∧ G i t = 0 := by
  apply (holes_pos_iff G i).mp
  have := g.gain i j
  omega

theorem Thin.unique (g : Thin k G) {i j t : V} (d : G i j = 2) (e : G i t = 2) :
    j = t := by
  by_contra hjt
  have r := sum_le_sum_of_subset (f := excess G i) (subset_univ ({j,t} : Finset V))
  have zt := g.diag i
  have ij : i ≠ j := by grind
  have it : i ≠ t := by grind
  have b := r.trans ((g.budget i).trans (g.zeros.card i))
  simp [excess, ij, it, d, e, hjt] at b

theorem Thin.simple_degree (g : Thin k G) (s : Simple G) (i : V) :
    degree G i + #(holes G i) = k + 1 := by
  have z : ∑ j, excess G i j = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases h : i = j
    · subst j
      simp [excess, g.diag]
    · simp [excess, h, Nat.sub_eq_zero_of_le (s i j)]
  have := row_account G i
  have := g.card
  omega

end ExactSwitch
