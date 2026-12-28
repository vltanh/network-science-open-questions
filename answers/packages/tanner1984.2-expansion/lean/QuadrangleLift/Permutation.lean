module

public import QuadrangleLift.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace QuadrangleLift

variable {h : ℕ}

def allowed (A B : Finset (Fin h)) : Finset (Equiv.Perm (Fin h)) :=
  univ.filter fun p => ∀ x ∈ A, p x ∈ B

private lemma move_source (A B U : Finset (Fin h)) (hu : U.card = A.card) :
    (allowed A B).card ≤ (allowed U B).card := by
  let e : {x // x ∈ U} ≃ {x // x ∈ A} := Fintype.equivOfCardEq (by simpa using hu)
  let f := Equiv.extendSubtype e
  refine card_le_card_of_injOn (fun p => p * f) ?_ ?_
  · intro p hp
    refine mem_filter.mpr ⟨mem_univ _, fun x hx => (mem_filter.mp hp).2 _ ?_⟩
    change f x ∈ A
    rw [show f x = (e ⟨x, hx⟩).val from Equiv.extendSubtype_apply_of_mem e x hx]
    exact (e ⟨x, hx⟩).property
  · exact fun _ _ _ _ h => mul_right_cancel h

private lemma pullback (p : Equiv.Perm (Fin h)) (k : ℕ) (B : Finset (Fin h)) :
    (((univ : Finset (Fin h)).powersetCard k).filter fun U => ∀ x ∈ U, p x ∈ B).card =
      B.card.choose k := by
  have aux : ((univ : Finset (Fin h)).powersetCard k).filter (fun U => ∀ x ∈ U, p x ∈ B) =
      (B.image p.symm).powersetCard k := by
    ext U
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    rw [and_comm]
    have hb : ∀ x, x ∈ B.image p.symm ↔ p x ∈ B := by
      intro x
      simp [Equiv.symm_apply_eq]
    simp [subset_iff, hb]
  rw [aux, card_powersetCard, card_image_of_injective _ p.symm.injective]

private lemma count_traps (A B : Finset (Fin h)) :
    h.choose A.card * (allowed A B).card ≤
      Fintype.card (Equiv.Perm (Fin h)) * B.card.choose A.card := by
  let U := (univ : Finset (Fin h)).powersetCard A.card
  calc
    _ = ∑ _ ∈ U, (allowed A B).card := by simp [U]
    _ ≤ ∑ S ∈ U, (allowed S B).card :=
      sum_le_sum fun S hS => move_source _ _ _ (mem_powersetCard.mp hS).2
    _ = ∑ _ : Equiv.Perm (Fin h), B.card.choose A.card := by
      simp only [allowed, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [← card_filter]
      exact pullback p A.card B
    _ = _ := by simp

private lemma choose_power (b h k : ℕ) (hb : b ≤ h) :
    b.choose k * h ^ k ≤ h.choose k * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hi : (b - k) * h ≤ (h - k) * b := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm h b]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k hb) _
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k + 1 from Nat.succ_pos k)
    calc
      _ = (b.choose (k + 1) * (k + 1)) * h ^ (k + 1) := by ring
      _ = b.choose k * h ^ k * ((b - k) * h) := by rw [Nat.choose_succ_right_eq]; ring
      _ ≤ h.choose k * b ^ k * ((h - k) * b) := Nat.mul_le_mul ih hi
      _ = h.choose k * (h - k) * b ^ (k + 1) := by ring
      _ = _ := by rw [← Nat.choose_succ_right_eq]; ring

/-- Hypergeometric bound for the images of a fixed set. See `lem:permutation`. -/
theorem permutation (h : ℕ) (hh : 0 < h) (A B : Finset (Fin h)) :
    (((univ : Finset (Equiv.Perm (Fin h))).filter fun p => ∀ x ∈ A, p x ∈ B).card : ℝ) ≤
      (Fintype.card (Equiv.Perm (Fin h)) : ℝ) * ((B.card : ℝ) / h) ^ A.card := by
  have hA : A.card ≤ h := by simpa using A.card_le_univ
  have hB : B.card ≤ h := by simpa using B.card_le_univ
  let N := Fintype.card (Equiv.Perm (Fin h))
  have key : (allowed A B).card * h ^ A.card ≤ N * B.card ^ A.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos hA)
    calc
      _ = (h.choose A.card * (allowed A B).card) * h ^ A.card := by ring
      _ ≤ (N * B.card.choose A.card) * h ^ A.card :=
        Nat.mul_le_mul_right _ (count_traps A B)
      _ = N * (B.card.choose A.card * h ^ A.card) := by ring
      _ ≤ N * (h.choose A.card * B.card ^ A.card) :=
        Nat.mul_le_mul_left _ (choose_power _ _ _ hB)
      _ = _ := by ring
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact_mod_cast key

end QuadrangleLift
