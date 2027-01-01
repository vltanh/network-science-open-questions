module

public import Triples.Sharp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {p : ℕ} {T D : ℤ}

private abbrev byIndex (p : ℕ) := extend (D := Fin p) (fun _ _ : Empty => False)

private theorem paddingInjective (hg : 6*(p : ℤ) ≤ T - 3*(T/4) - 3*D) :
    Function.Injective (padding p T D) := by
  rintro (i|i|i|i) (j|j|j|j) h <;> try contradiction
  all_goals simp only [padding, triples] at h; simp [Fin.ext_iff]; omega

/-- Any entry smaller than the first low at i has an earlier index. -/
private theorem smaller (hg : 6*(p : ℤ) ≤ T - 3*(T/4) - 3*D) (i : Fin p) (x : Item Empty (Fin p))
    (h : padding p T D x < padding p T D (first i)) :
    ∃ j < i, byIndex p (third j) x := by
  rcases x with j|j|j|j
  · exact j.elim
  all_goals simp only [padding, triples] at h
  · exact ⟨j, by omega, rfl⟩
  · exact ⟨j, by omega, rfl⟩
  · omega

private theorem paddingUnique (hg : 6*(p : ℤ) ≤ T - 3*(T/4) - 3*D)
    (R : Item Empty (Fin p) → Item Empty (Fin p) → Prop)
    (hR : Solution (padding p T D) T R) :
    R = byIndex p := by
  let f := padding p T D
  have hi : Function.Injective f := paddingInjective hg
  have rows (i : Fin p) : R (third i) = byIndex p (third i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      obtain ⟨x, y, _, _, hxy, he, hr⟩ := hR.2 (third i)
      have lower (z) (hz : R (third i) z) : f (first i) ≤ f z := by
        by_contra! h
        obtain ⟨j, hj, h₀⟩ := smaller hg i z h
        have h₁ : R (third j) z := by rw [ih j hj]; exact h₀
        have hr' : R (third j) = R (third i) :=
          (hR.1 _ _ h₁).symm.trans (hR.1 _ _ hz)
        have hij : R (third j) (third i) := by rw [hr', hr]; exact Or.inl rfl
        rw [ih j hj] at hij
        exact hj.ne hij
      have hx := lower x ((hr x).mpr (Or.inr (Or.inl rfl)))
      have hy := lower y ((hr y).mpr (Or.inr (Or.inr rfl)))
      have hs : f x + f y = f (first i) + f (second i) := by
        simp only [f, padding, triples] at he ⊢
        omega
      have hd : f (second i) = f (first i) + 1 := by simp only [f, padding, triples]; omega
      have hne := hi.ne hxy
      have pairs : (x = first i ∧ y = second i) ∨ (x = second i ∧ y = first i) := by
        simp only [← hi.eq_iff]
        omega
      funext z
      apply propext
      rw [hr]
      rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases z with z|z|z|z <;> simp [byIndex, extend, first, second, third, key, eq_comm]
  funext x
  rcases x with x|x
  · exact x.elim
  · have hx : R (third (key x)) (.inr x) := by rw [rows]; exact rfl
    rw [hR.1 _ _ hx, rows]
    funext u
    cases u <;> rfl

/-- The padding has exactly the partition by equal indices. See `lem:forced`. -/
theorem forced (p : ℕ) (T D : ℤ) (hD : 0 ≤ D)
    (hT : 24*(p : ℤ) + 12*D ≤ T + 3*(T%4)) :
    let f := padding p T D
    ValidList f p T ∧ (∀ i, T/4 + D < f i ∧ f i < T - 2*(T/4) - D) ∧
      Solution f T (extend (fun _ _ : Empty => False)) ∧
      Nat.card (Parts f T) = 1 := by
  have hg : 6*(p : ℤ) ≤ T - 3*(T/4) - 3*D := by omega
  have hl (i) : T/4 + D < padding p T D i := by
    rcases i with i|i|i|i
    · exact i.elim
    all_goals simp only [padding, triples]; omega
  obtain ⟨hv, hb, sol⟩ := rowList T D
    (fun i : Fin p => T/4 + D + 2*i.val + 1)
    (fun i => T/4 + D + 2*i.val + 2) hD (paddingInjective hg) hl
  refine ⟨hv, hb, sol, Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨_, sol⟩⟩⟩
  exact (paddingUnique hg _ x.property).trans (paddingUnique hg _ y.property).symm

/-- The shell with forced padding preserves the matching set. See `thm:direct`. -/
theorem direct (r t m : ℕ) (T : ℤ) (a b c : Fin r → ℤ) (h : Source a b c t)
    (hm : r < m) (hT : 24*((m-r : ℕ) : ℤ) + 12*(8*t) ≤ T + 3*(T%4)) :
    Direct a b c t m T := by
  let p := m-r
  have hm' : p+r = m := Nat.sub_add_cancel hm.le
  have ht : 24*(t : ℤ) ≤ T - 3*(T/4) := by omega
  obtain ⟨hv, hb, _, hone⟩ := forced p T (8*t) (by omega) hT
  obtain ⟨hsep, valid⟩ := sourceShell h hm' ht hv hb
  obtain ⟨e⟩ := (factor _ _ _ _ _ _ _ _ hsep).1
  obtain ⟨hu, ⟨w⟩⟩ := Nat.card_eq_one_iff_unique.mp hone
  let _ := uniqueOfSubsingleton w
  let e' := e.trans (Equiv.prodUnique _ _)
  exact ⟨valid, ⟨e'⟩, Nat.card_congr e', e'.nonempty_congr⟩

end Triples
