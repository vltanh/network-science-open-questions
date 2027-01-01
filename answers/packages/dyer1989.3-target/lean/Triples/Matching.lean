module

public import Triples.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Option

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

private lemma diagonal (s : ℕ)
    (w : Pairings (index s) (index s) (fun i => 2*index s i)) :
    w.val = (Equiv.refl _, Equiv.refl _) := by
  obtain ⟨⟨p, q⟩, hw⟩ := w
  have both (i : Fin s) : p i = i ∧ q i = i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hp : i ≤ p i := by
        by_contra! h
        exact h.ne (p.injective (ih (p i) h).1)
      have hq : i ≤ q i := by
        by_contra! h
        exact h.ne (q.injective (ih (q i) h).2)
      have h := hw i
      simp only [index] at h
      constructor <;> apply Fin.ext <;> omega
  exact Prod.ext (Equiv.ext fun i => (both i).1) (Equiv.ext fun i => (both i).2)

/-- The normalization boundary has the identity matching as its unique solution. See `lem:normal`. -/
theorem normal (s : ℕ) :
    Nat.card (Pairings (index s) (index s) (fun i => 2*index s i)) = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun w v => Subtype.ext ?_⟩, ?_⟩
  · exact (diagonal s w).trans (diagonal s v).symm
  · exact ⟨(Equiv.refl _, Equiv.refl _), fun i => (two_mul _).symm⟩

variable {D U : Type}

private def addZero (x : D → ℤ) : Option D → ℤ
  | none => 0
  | some i => x i

private lemma fixNone (p : Equiv.Perm (Option D)) (h : p none = none) :
    p.removeNone.optionCongr = p := by
  apply Equiv.ext
  rintro (_ | i)
  · simpa using h.symm
  · apply Equiv.removeNone_some
    cases e : p (some i) with
    | none => exact False.elim (Option.some_ne_none i (p.injective (e.trans h.symm)))
    | some k => exact ⟨k, rfl⟩

private lemma zeroEquiv (x y z : D → ℤ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    Nonempty (Pairings x y z ≃ Pairings (addZero x) (addZero y) (addZero z)) := by
  let extendZero : Pairings x y z → Pairings (addZero x) (addZero y) (addZero z) :=
    fun w => ⟨(w.val.1.optionCongr, w.val.2.optionCongr), by
      rintro (_ | i)
      · simp [addZero]
      · simpa [addZero] using w.property i⟩
  refine ⟨Equiv.ofBijective extendZero ⟨?_, ?_⟩⟩
  · intro u v h
    have he := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (Equiv.optionCongr_injective (congrArg Prod.fst he))
      (Equiv.optionCongr_injective (congrArg Prod.snd he)))
  · rintro ⟨⟨p, q⟩, hw⟩
    have hpq : p none = none ∧ q none = none := by
      have e := hw none
      change addZero x (p none) + addZero y (q none) = 0 at e
      cases h : p none <;> cases h' : q none <;> simp [h, h', addZero] at e ⊢
      all_goals
        first
        | exact (ne_of_gt (hy _)) e
        | exact (ne_of_gt (hx _)) e
        | exact (ne_of_gt (add_pos (hx _) (hy _))) e
    have h₁ := fixNone p hpq.1
    have h₂ := fixNone q hpq.2
    have he (i : D) : x (p.removeNone i) + y (q.removeNone i) = z i := by
      have hs := hw (some i)
      change addZero x (p (some i)) + addZero y (q (some i)) = z i at hs
      rw [← h₁, ← h₂] at hs
      exact hs
    refine ⟨⟨(p.removeNone, q.removeNone), he⟩, Subtype.ext (Prod.ext h₁ h₂)⟩

private lemma changeIndices (e : U ≃ D) (x y z : D → ℤ) :
    Nonempty (Pairings x y z ≃ Pairings (x ∘ e) (y ∘ e) (z ∘ e)) := by
  refine ⟨Equiv.subtypeEquiv (Equiv.prodCongr e.symm.permCongr e.symm.permCongr) ?_⟩
  rintro ⟨p, q⟩
  simp only [Equiv.prodCongr_apply, Prod.map, Function.comp_apply, Equiv.permCongr_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]
  exact e.surjective.forall

lemma selfSlot {r : ℕ} (f : Fin r → ℤ) : slot (s := r) f = f := by
  funext i
  simp [slot]

private lemma extraSlot {r : ℕ} (f : Fin r → ℤ) :
    (slot (s := r+1) f) ∘ finSuccEquivLast.symm = addZero f := by
  funext i
  cases i <;> simp [slot, addZero]

lemma oddSizeCases (r : ℕ) : oddSize r = r+1 ∨ oddSize r = r := by
  unfold oddSize
  split <;> simp

lemma slotTotal {r : ℕ} (f : Fin r → ℤ) :
    ∑ i : Fin (oddSize r), slot f i = ∑ i, f i := by
  rcases oddSizeCases r with ho | ho <;> rw [ho]
  · rw [← finSuccEquivLast.symm.sum_comp (slot (s := r+1) f)]
    change ∑ i, ((slot (s := r+1) f) ∘ finSuccEquivLast.symm) i = _
    rw [extraSlot, Fintype.sum_option]
    simp [addZero]
  · rw [selfSlot]

/-- An extra zero slot, when needed to make the size odd, preserves all matchings. See `lem:adjunction`. -/
theorem adjunction (r : ℕ) (x y z : Fin r → ℤ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    Nonempty (Pairings (slot (s := oddSize r) x) (slot y) (slot z) ≃ Pairings x y z) := by
  rcases oddSizeCases r with ho | ho <;> rw [ho]
  · have hh := changeIndices finSuccEquivLast.symm (slot (s := r+1) x) (slot y) (slot z)
    rw [extraSlot, extraSlot, extraSlot] at hh
    obtain ⟨e⟩ := hh
    obtain ⟨e'⟩ := zeroEquiv x y z hx hy
    exact ⟨e.trans e'.symm⟩
  · rw [selfSlot, selfSlot, selfSlot]
    exact ⟨Equiv.refl _⟩

end Triples
