module

public import TreeDemand.Prices

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeDemand

variable {V : Type}

private lemma short_lab (D : Reading V) (x : V) (i : Label) (hs : D.a x i < 3)
    (hz : charge D x = 0) : D.lab x = i := by
  rcases D.shortA x i hs with h|h
  · exact D.hit x i h
  · fin_cases i
    · change D.p (.inl 0) = .inr x at h
      rw [D.root] at h
      contradiction
    · change D.p (.inl 1) = .inr x at h
      simp [charge, h] at hz
    · change D.p (.inl 2) = .inr x at h
      simp [charge, h] at hz

/-- Deficits of short paths are paid for by terminal parents. See `lem:decode`. -/
theorem decode (V : Type) (D : Reading V) :
    (∀ x i, terminal (D.lab x) i ≤ D.a x i + 2*charge D x) ∧
    (∀ x y, x ≠ y → pairCost (D.lab x) (D.lab y) ≤ D.b x y + 2*(charge D x + charge D y)) := by
  constructor
  · intro x i
    have h := D.minA x i
    unfold terminal
    by_cases s : D.a x i < 3
    · by_cases z : charge D x = 0
      · rw [ite_eq_left (short_lab D x i s z)]
        omega
      · split <;> omega
    · split <;> omega
  · intro x y hxy
    have h := D.minB x y hxy
    unfold pairCost
    by_cases s : D.b x y < 4
    · by_cases z : charge D x + charge D y = 0
      · have e : D.lab x = D.lab y := by
          rcases D.shortB x y hxy s with hp|hp|⟨i,hx,hy⟩
          · exact D.inheritLab x y hp
          · exact (D.inheritLab y x hp).symm
          · exact (short_lab D x i hx (by omega)).trans (short_lab D y i hy (by omega)).symm
        rw [ite_eq_left e]
        omega
      · split <;> omega
    · split <;> omega

private lemma parent_sum [Fintype V] (x : Label ⊕ V) :
    (∑ y : V, if x = .inr y then 1 else 0 : ℕ) ≤ 1 := by
  cases x with
  | inl i => simp
  | inr z => simp

/-- The total parent charge is bounded by the number of nonroot terminals. See `lem:charge`. -/
theorem chargeBound (V : Type) [Fintype V] (D : Reading V) :
    ∑ x, charge D x ≤ 2 := by
  simp only [charge, sum_add_distrib]
  exact Nat.add_le_add (parent_sum (D.p (.inl 1))) (parent_sum (D.p (.inl 2)))

end TreeDemand
