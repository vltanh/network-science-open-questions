module

public import IsomerDelay.Alloc

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

variable {I : Type*} [DecidableEq I] {s t O : Finset I} {U R : I → ℕ}
  {h L H M b m : ℕ}

/-- Sorting by capacity and then by available mass maximizes the same
quantities in lexicographic order on sums. -/
theorem priority (le : s.card ≤ t.card)
    (top : ∀ i ∈ s \ t, ∀ j ∈ t \ s, U i < U j ∨ U i = U j ∧ R i ≤ R j) :
    ∑ i ∈ s, U i ≤ ∑ i ∈ t, U i ∧
    (∑ i ∈ s, U i = ∑ i ∈ t, U i → ∑ i ∈ s, R i ≤ ∑ i ∈ t, R i) := by
  constructor
  · apply greedy_sum U le
    intro i hi j hj
    have := top i hi j hj
    omega
  intro eq
  let base := ∑ i ∈ s, R i
  have both : ∑ i ∈ s, (U i * base + R i) ≤ ∑ i ∈ t, (U i * base + R i) := by
    apply greedy_sum (fun i => U i * base + R i) le
    intro i hi j hj
    rcases top i hi j hj with less | ⟨same,more⟩
    · have b : R i ≤ base := single_le_sum (by simp) (mem_sdiff.mp hi).1
      have rise := Nat.mul_le_mul_right base less
      rw [Nat.succ_mul] at rise
      omega
    · rw [same]
      omega
  simp only [sum_add_distrib, ← sum_mul, eq] at both
  omega

/-- Aggregate row feasibility. The compulsory groups can jointly take
[L,H] units and contain M future incidences. Of the other groups, b
cannot be touched. The chosen t consists of the first optional groups in
decreasing order of capacity, breaking ties by available incidences. -/
theorem row_test (box0 : L ≤ H) (mass0 : H ≤ M)
    (pos : ∀ i ∈ O, 1 ≤ U i) (cap : ∀ i ∈ O, U i ≤ R i)
    (sub : t ⊆ O) (size : t.card = min O.card (h-L))
    (top : ∀ i ∈ O \ t, ∀ j ∈ t, U i < U j ∨ U i = U j ∧ R i ≤ R j) :
    (∃ s ⊆ O, b + O.card ≤ m + s.card ∧
      (b + O.card ≤ s.card ∨ h < M + ∑ i ∈ s, R i) ∧
      ∃ x, L ≤ x ∧ x ≤ H ∧ ∃ f : I → ℕ,
        (∀ i ∈ s, 1 ≤ f i ∧ f i ≤ U i) ∧ x + ∑ i ∈ s, f i = h) ↔
    L + t.card ≤ h ∧ h ≤ H + ∑ i ∈ t, U i ∧ b + O.card ≤ m + t.card ∧
      (b + O.card ≤ t.card ∨ h < M + ∑ i ∈ t, R i) := by
  constructor
  · rintro ⟨s, some, enough, net, row⟩
    have bounds := (group_box box0 (fun i hi => pos i (some hi))).mp row
    have amount := card_le_card some
    have le : s.card ≤ t.card := by omega
    have chosen := priority (U := U) (R := R) le
      (fun i hi j hj => top i (mem_sdiff.mpr
        ⟨some (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩) j (mem_sdiff.mp hj).1)
    have room : ∑ i ∈ t, U i ≤ ∑ i ∈ t, R i := sum_le_sum fun i hi => cap i (sub hi)
    omega
  · rintro ⟨a,b,c,d⟩
    exact ⟨t, sub, c, d, (group_box box0 (fun i hi => pos i (sub hi))).mpr ⟨a,b⟩⟩

end IsomerDelay
