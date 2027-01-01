module

public import Triples.Endpoint

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {m : ℕ} {V : Type} [Fintype V]

private theorem triples (hc : Fintype.card V = 3*m) (T : ℤ)
    (x y z : Fin m → ℤ)
    (hi : Function.Injective (Sum.elim x (Sum.elim y z)))
    (hb : ∀ i, T < 4*x i ∧ T < 4*y i ∧ T < 4*z i)
    (ht : ∀ i, x i + y i + z i = T) :
    ∃ a : V → ℤ, ValidList a m T ∧ Nonempty (Parts a T) := by
  let a := Sum.elim x (Sum.elim y z)
  let e : V ≃ Fin m ⊕ Fin m ⊕ Fin m := Fintype.equivOfCardEq (by
    simp only [hc, Fintype.card_sum, Fintype.card_fin]
    omega)
  have hsol : Nonempty (Parts a T) := by
    refine ⟨fun i j => key i = key j, ?_, ?_⟩
    · intro i j h
      funext u
      simp only [h]
    · rintro (i|i|i)
      · refine ⟨.inr (.inl i), .inr (.inr i), by simp, by simp, by simp, ht i, ?_⟩
        rintro (u|u|u) <;> simp [key, eq_comm]
      · refine ⟨.inl i, .inr (.inr i), by simp, by simp, by simp, ?_, ?_⟩
        · change y i + x i + z i = T
          rw [add_comm (y i), ht]
        · rintro (u|u|u) <;> simp [key, eq_comm]
      · refine ⟨.inl i, .inr (.inl i), by simp, by simp, by simp, ?_, ?_⟩
        · change z i + x i + y i = T
          rw [add_assoc, add_comm, ht]
        · rintro (u|u|u) <;> simp [key, eq_comm]
  refine ⟨a ∘ e, ⟨hc, hi.comp e.injective, ?_, ?_⟩, relabel e _ _ T (fun _ => rfl) hsol⟩
  · intro j
    change T < 4*a (e j) ∧ 2*a (e j) < T
    rcases e j with i|i|i <;> have := hb i <;> have := ht i <;> simp [a] <;> omega
  · simp only [Function.comp_apply, e.sum_comp a]
    have h := Fintype.sum_congr _ _ ht
    simpa only [a, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_add_distrib,
      add_assoc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- One-based index of the second partner in each row. -/
private def partner (i : Fin m) : ℤ :=
  if 2*(i.val+1) ≤ m then (m : ℤ)+1 - 2*(i.val+1)
  else 2*(m : ℤ)+2 - ↑(m%2) - 2*(i.val+1)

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

private theorem witness (hc : Fintype.card V = 3*m) (T : ℤ)
    (h : 18*(m : ℤ)+6 ≤ T+3*(T%4)) :
    ∃ a : V → ℤ, ValidList a m T ∧ Nonempty (Parts a T) := by
  let L := T/4
  let x (i : Fin m) := L + (i.val : ℤ) + 1
  let y (i : Fin m) := L + m + partner i
  let z (i : Fin m) := T - x i - y i
  have bands (i : Fin m) :
      L < x i ∧ x i ≤ L + m ∧ L + m < y i ∧ y i ≤ L + 2*m ∧ L + 2*m < z i := by
    have := partner_bounds i
    unfold z y x L
    omega
  refine triples hc T x y z ?_ ?_ (fun i => by unfold z; omega)
  · rintro (i|i|i) (j|j|j) e
    all_goals
      have hi := bands i
      have hj := bands j
      simp only [Sum.elim_inl, Sum.elim_inr] at e
      try omega
    · have e' : i = j := Fin.ext (by unfold x at e; omega)
      rw [e']
    · have e' := partner_injective m (a₁ := i) (a₂ := j) (by unfold y at e; omega)
      rw [e']
    · have e' := pair_injective m (a₁ := i) (a₂ := j) (by dsimp; unfold z x y at e; omega)
      rw [e']
  · intro i
    have := bands i
    have hL : T < 4*(L+1) := by unfold L; omega
    omega

/-- The same arithmetic criterion characterizes attainable targets with or without a partition. See `thm:attainable`. -/
theorem attainable (V : Type) [Fintype V] (m : ℕ) (T : ℤ)
    (hm : 0 < m) (hc : Fintype.card V = 3*m) :
    ((∃ a : V → ℤ, ValidList a m T) ↔ 18*(m : ℤ)+6 ≤ T+3*(T%4)) ∧
    ((∃ a : V → ℤ, ValidList a m T ∧ Nonempty (Parts a T)) ↔
      18*(m : ℤ)+6 ≤ T+3*(T%4)) := by
  have lower : (∃ a : V → ℤ, ValidList a m T) → 18*(m : ℤ)+6 ≤ T+3*(T%4) := by
    rintro ⟨a, ha⟩
    have := meanBound a m T hm ha
    omega
  refine ⟨⟨lower, ?_⟩, ⟨?_, witness hc T⟩⟩
  · intro h
    obtain ⟨a, ha, _⟩ := witness hc T h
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
