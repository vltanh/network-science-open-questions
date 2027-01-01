module

public import Triples.Endpoint

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {m : ℕ}

private theorem rowsSolution (T : ℤ) (x y : Fin m → ℤ) :
    Solution (triples T x y) T (extend (fun _ _ : Empty => False)) := by
  constructor
  · rintro (i|i) (j|j) h <;> try contradiction
    change key i = key j at h
    funext u
    cases u <;> simp only [extend, h]
  · rintro (i|i|i|i)
    · exact i.elim
    · refine ⟨second i, third i, by simp, by simp, by simp, by simp only [triples]; omega, ?_⟩
      rintro (u|u|u|u) <;> simp [extend, key, second, third, eq_comm]
    · refine ⟨first i, third i, by simp, by simp, by simp, by simp only [triples]; omega, ?_⟩
      rintro (u|u|u|u) <;> simp [extend, key, first, third, eq_comm]
    · refine ⟨first i, second i, by simp, by simp, by simp, by simp only [triples]; omega, ?_⟩
      rintro (u|u|u|u) <;> simp [extend, key, first, second, eq_comm]

/-- Lower margins for each row imply both upper bounds by summing the companions. -/
lemma rowList (T D : ℤ) (x y : Fin m → ℤ) (hD : 0 ≤ D)
    (hi : Function.Injective (triples T x y))
    (hl : ∀ i, T/4 + D < triples T x y i) :
    let f := triples T x y
    ValidList f m T ∧ (∀ i, T/4 + D < f i ∧ f i < T - 2*(T/4) - D) ∧
      Solution f T (extend (fun _ _ : Empty => False)) := by
  have sol := rowsSolution T x y
  have high (i) : triples T x y i < T - 2*(T/4) - D ∧ 2*triples T x y i < T := by
    obtain ⟨j,k,_,_,_,hs,_⟩ := sol.2 i
    have hj := hl j
    have hk := hl k
    omega
  refine ⟨⟨?_, hi, ?_, ?_⟩, fun i => ⟨hl i, (high i).1⟩, sol⟩
  · simp [Item]
    omega
  · intro i
    exact ⟨by have := hl i; omega, (high i).2⟩
  · simp only [Fintype.sum_sum_type, triples, sum_of_isEmpty, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

private theorem partner_bounds (i : Fin m) :
    1 ≤ partner i ∧ partner i ≤ m ∧ 2*((i.val : ℤ)+1 + partner i) ≤ 3*m+2 := by
  unfold partner
  split <;> omega

private theorem partner_injective (m : ℕ) : Function.Injective (@partner m) := by
  intro i j h
  apply Fin.ext
  unfold partner at h
  split_ifs at h <;> omega

private theorem pair_injective (m : ℕ) :
    Function.Injective (fun i : Fin m => (i.val : ℤ)+1 + partner i) := by
  intro i j h
  apply Fin.ext
  dsimp [partner] at h
  split_ifs at h <;> omega

/-- The middle list has a partition by row and is separated from both ends. See `lem:middle`. -/
theorem middle (p : ℕ) (T D : ℤ) (hD : 0 ≤ D)
    (hT : 18*(p : ℤ) + 6 + 12*D ≤ T + 3*(T%4)) :
    let f := bands p T D
    ValidList f p T ∧ (∀ i, T/4 + D < f i ∧ f i < T - 2*(T/4) - D) ∧
      Solution f T (extend (fun _ _ : Empty => False)) := by
  let L := T/4 + D
  let x (i : Fin p) := L + (i.val : ℤ) + 1
  let y (i : Fin p) := L + p + partner i
  let z (i : Fin p) := T - x i - y i
  have bounds (i : Fin p) :
      L < x i ∧ x i ≤ L + p ∧ L + p < y i ∧ y i ≤ L + 2*p ∧ L + 2*p < z i := by
    have := partner_bounds i
    unfold z y x L
    omega
  refine rowList T D x y hD ?_ ?_
  · rintro (i|i|i|i) (j|j|j|j) e <;> try contradiction
    all_goals
      have hi := bounds i
      have hj := bounds j
      unfold z at hi hj
      simp only [triples] at e
      try omega
    · have e' : i = j := Fin.ext (by unfold x at e; omega)
      rw [e']
    · have e' := partner_injective p (a₁ := i) (a₂ := j) (by unfold y at e; omega)
      rw [e']
    · have e' := pair_injective p (a₁ := i) (a₂ := j) (by dsimp; unfold x y at e; omega)
      rw [e']
  · rintro (i|i|i|i)
    · exact i.elim
    all_goals
      have hi := bounds i
      unfold z L at hi
      simp only [triples]
      omega

/-- A residue test characterizes existence of valid lists and of valid solvable lists.
See `thm:attainable`. -/
theorem attainable (V : Type) [Fintype V] (m : ℕ) (T : ℤ)
    (hm : 0 < m) (hc : Fintype.card V = 3*m) :
    ((∃ a : V → ℤ, ValidList a m T) ↔ 18*(m : ℤ)+6 ≤ T+3*(T%4)) ∧
    ((∃ a : V → ℤ, ValidList a m T ∧ Nonempty (Parts a T)) ↔
      18*(m : ℤ)+6 ≤ T+3*(T%4)) := by
  have lower : (∃ a : V → ℤ, ValidList a m T) → 18*(m : ℤ)+6 ≤ T+3*(T%4) := by
    rintro ⟨a, ha⟩
    have := meanBound V a m T hm ha
    omega
  have witness (h : 18*(m : ℤ)+6 ≤ T+3*(T%4)) :
      ∃ a : V → ℤ, ValidList a m T ∧ Nonempty (Parts a T) := by
    obtain ⟨⟨hcard, hi, hb, hs⟩, _, hsol⟩ := middle m T 0 le_rfl (by omega)
    let e := Fintype.equivOfCardEq (hc.trans hcard.symm)
    refine ⟨bands m T 0 ∘ e, ⟨hc, hi.comp e.injective, fun i => hb (e i), ?_⟩,
      relabel e _ _ _ (fun _ => rfl) ⟨_, hsol⟩⟩
    exact (e.sum_comp (bands m T 0)).trans hs
  refine ⟨⟨lower, ?_⟩, ⟨?_, witness⟩⟩
  · intro h
    obtain ⟨a, ha, _⟩ := witness h
    exact ⟨a, ha⟩
  · rintro ⟨a, ha, _⟩
    exact lower ⟨a, ha⟩

/-- The minimum attainable target has a solvable list for either parity. See `thm:minimumTarget`. -/
theorem minimumTarget (V : Type) [Fintype V] (m : ℕ) (hm : 0 < m)
    (hc : Fintype.card V = 3*m) :
    let T := 18*(m : ℤ) - (if m % 2 = 0 then 1 else 3)
    IsLeast {B : ℤ | ∃ a : V → ℤ, ValidList a m B} T ∧
      ∃ a : V → ℤ, ValidList a m T ∧ Nonempty (Parts a T) := by
  let T := 18*(m : ℤ) - (if m % 2 = 0 then 1 else 3)
  have hw := (attainable V m T hm hc).2.mpr (by unfold T; split <;> omega)
  obtain ⟨a, ha, hs⟩ := hw
  refine ⟨⟨⟨a, ha⟩, ?_⟩, ⟨a, ha, hs⟩⟩
  intro B h
  have := (attainable V m B hm hc).1.mp h
  change T ≤ B
  unfold T
  split <;> omega

end Triples
