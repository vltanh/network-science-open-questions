module

public import BalancedExchange.Quartet

@[expose] public section
open Finset
namespace BalancedExchange

variable {V : Type} [DecidableEq V] {w : V → V → ℝ} {a : V → ℝ}
  {L : Finset (Finset V)} {c : Finset V → ℝ} {u v s t : V}

def Separates (A : Finset V) (u v s t : V) : Prop :=
  (u ∈ A ∧ v ∈ A ∧ s ∉ A ∧ t ∉ A) ∨ (s ∈ A ∧ t ∈ A ∧ u ∉ A ∧ v ∉ A)

theorem split_witness (rep : Represents w a L c) (pos : ∀ S ∈ L, 0 ≤ c S)
    (uv : u ≠ v) (us : u ≠ s) (vt : v ≠ t) (st : s ≠ t)
    (larger : w u s + w v t < w u v + w s t) :
    ∃ A ∈ L, Separates A u s v t := by
  by_contra! fail
  have part : ∀ A ∈ L,
      (if u ∈ A ∧ s ∈ A then c A else 0) + (if v ∈ A ∧ t ∈ A then c A else 0) ≤
      (if u ∈ A ∧ v ∈ A then c A else 0) + (if s ∈ A ∧ t ∈ A then c A else 0) := by
    intro A ha
    have bad := fail A ha
    unfold Separates at bad
    have nn := pos A ha
    split_ifs <;> grind
  have le := sum_le_sum part
  simp only [sum_add_distrib] at le
  rw [rep _ _ us, rep _ _ vt, rep _ _ uv, rep _ _ st] at larger
  linarith

/-- Distinct quartet splits cannot both occur in a hierarchy.
    See `lem:quartet`. -/
theorem four_of_rep (sym : ∀ u v, w u v = w v u) (rep : Represents w a L c)
    (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 ≤ c S) : FourPoint w := by
  intro u v s t uv us ut vs vt st
  by_contra! large
  obtain ⟨l, r⟩ := max_lt_iff.mp large
  obtain ⟨A, ha, first⟩ := split_witness rep pos uv us vt st l
  rw [sym s t] at r
  obtain ⟨D, hd, second⟩ := split_witness rep pos uv ut vs (Ne.symm st) r
  unfold Separates at first second
  rcases lam A ha D hd with sub | sub | dis
  · grind
  · grind
  · rw [disjoint_left] at dis
    grind

end BalancedExchange
