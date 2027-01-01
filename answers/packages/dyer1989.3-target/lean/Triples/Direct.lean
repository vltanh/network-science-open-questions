module

public import Triples.Sharp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {p q D : ℕ}

private abbrev byIndex (p : ℕ) := extend (D := Fin p) (fun _ _ : Empty => False)

private theorem byIndexSol (p q D : ℕ) :
    Solution (padding p q D) (12*q) (byIndex p) := by
  constructor
  · rintro (i|i) (j|j) h <;> try contradiction
    change key i = key j at h
    funext u
    cases u <;> simp only [byIndex, extend, h]
  · rintro (i|i|i|i)
    · exact i.elim
    · refine ⟨second i, third i, by simp, by simp, by simp, by simp [padding]; omega, ?_⟩
      rintro (x|x|x|x) <;> simp [byIndex, extend, key, second, third, eq_comm]
    · refine ⟨first i, third i, by simp, by simp, by simp, by simp [padding]; omega, ?_⟩
      rintro (x|x|x|x) <;> simp [byIndex, extend, key, first, third, eq_comm]
    · refine ⟨first i, second i, by simp, by simp, by simp, by simp [padding]; omega, ?_⟩
      rintro (x|x|x|x) <;> simp [byIndex, extend, key, first, second, eq_comm]

private theorem paddingInjective (hq : D + 2*p ≤ q) : Function.Injective (padding p q D) := by
  rintro (i|i|i|i) (j|j|j|j) h <;> try contradiction
  all_goals simp only [padding] at h; simp [Fin.ext_iff]; omega

/-- Any entry smaller than the first low at i has an earlier index. -/
private theorem smaller (hq : D + 2*p ≤ q) (i : Fin p) (x : Item Empty (Fin p))
    (h : padding p q D x < padding p q D (first i)) :
    ∃ j < i, byIndex p (third j) x := by
  rcases x with j|j|j|j
  · exact j.elim
  all_goals simp only [padding] at h
  · exact ⟨j, by omega, rfl⟩
  · exact ⟨j, by omega, rfl⟩
  · omega

private theorem paddingUnique (hq : D + 2*p ≤ q)
    (R : Item Empty (Fin p) → Item Empty (Fin p) → Prop)
    (hR : Solution (padding p q D) (12*q) R) :
    R = byIndex p := by
  let f := padding p q D
  have hi : Function.Injective f := paddingInjective hq
  have rows (i : Fin p) : R (third i) = byIndex p (third i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      obtain ⟨x, y, _, _, hxy, he, hr⟩ := hR.2 (third i)
      have lower (z) (hz : R (third i) z) : f (first i) ≤ f z := by
        by_contra! h
        obtain ⟨j, hj, h₀⟩ := smaller hq i z h
        have h₁ : R (third j) z := by rw [ih j hj]; exact h₀
        have hr' : R (third j) = R (third i) :=
          (hR.1 _ _ h₁).symm.trans (hR.1 _ _ hz)
        have hij : R (third j) (third i) := by rw [hr', hr]; exact Or.inl rfl
        rw [ih j hj] at hij
        exact hj.ne hij
      have hx := lower x ((hr x).mpr (Or.inr (Or.inl rfl)))
      have hy := lower y ((hr y).mpr (Or.inr (Or.inr rfl)))
      have hs : f x + f y = f (first i) + f (second i) := by
        simp only [f, padding] at he ⊢
        omega
      have hd : f (second i) = f (first i) + 1 := by simp only [f, padding]; omega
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
theorem forced (p q D : ℕ) (hq : D + 2*p ≤ q) :
    let f := padding p q D
    let T := 12*(q : ℤ)
    ValidList f p T ∧ (∀ i, 3*(q : ℤ) + D < f i ∧ f i < 6*(q : ℤ) - D) ∧
      Solution f T (extend (fun _ _ : Empty => False)) ∧
      Nat.card (Parts f T) = 1 := by
  let f := padding p q D
  have hb (i) : 3*(q : ℤ) + D < f i ∧ f i < 6*(q : ℤ) - D := by
    rcases i with i|i|i|i
    · exact i.elim
    all_goals simp only [f, padding]; omega
  have sol := byIndexSol p q D
  refine ⟨⟨?_, paddingInjective hq, ?_, ?_⟩, hb, sol, ?_⟩
  · simp [Item]
    omega
  · intro i
    have := hb i
    change 12*(q : ℤ) < 4*f i ∧ 2*f i < 12*q
    omega
  · simp only [Fintype.sum_sum_type, padding, sum_of_isEmpty, sum_add_distrib,
      sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨_, sol⟩⟩
    exact (paddingUnique hq _ x.property).trans (paddingUnique hq _ y.property).symm

/-- The shell with forced padding preserves the matching set. See `thm:direct`. -/
theorem direct (r t m q : ℕ) (a b c : Fin r → ℤ) (h : Source a b c t)
    (hm : r ≤ m) (hq : 2*(m-r) + 8*t ≤ q) :
    Direct a b c t m q := by
  let p := m-r
  let f := padding p q (8*t)
  let d := fun i => (t : ℤ) - c i
  obtain ⟨⟨hc, hf, _, hsum⟩, hb, _, hone⟩ := forced p q (8*t) (by unfold p; omega)
  obtain ⟨_, hi, hbounds, htotal⟩ := h
  have ha : Function.Injective a := by
    intro i j e
    exact Sum.inl.inj (hi (a₁ := .inl i) (a₂ := .inl j) e)
  have hbi : Function.Injective b := by
    intro i j e
    exact Sum.inl.inj (Sum.inr.inj (hi (a₁ := .inr (.inl i)) (a₂ := .inr (.inl j)) e))
  have hd : Function.Injective d := by
    intro i j e
    have heq : c i = c j := by unfold d at e; omega
    exact Sum.inr.inj (Sum.inr.inj (hi (a₁ := .inr (.inr i)) (a₂ := .inr (.inr j)) heq))
  have hsep : Separated f q t a b d := by
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · intro i; have := hbounds i; omega
    · intro i; have := hbounds i; omega
    · intro i; have := hbounds i; unfold d; omega
    · simpa only [Nat.cast_mul, Nat.cast_ofNat] using hb
  have hbalance : (∑ i, a i) + (∑ i, b i) = ∑ i, d i := by
    simp only [d, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hpr : p+r = m := Nat.sub_add_cancel hm
  have hv : ValidList (shell f q a b d) m (12*q) := by
    refine ⟨?_, shellInjective hsep hf ha hbi hd, ?_, ?_⟩
    · change Fintype.card (Item Empty (Fin p) ⊕ Fin r ⊕ Fin r ⊕ Fin r) = _
      rw [Fintype.card_sum, hc]
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · intro i
      have := shellBounds (by omega) hsep i
      omega
    · have hsum' : (∑ i, f i) = (p : ℤ)*(12*q) := hsum
      simp only [Fintype.sum_sum_type, shell, sum_add_distrib, sum_sub_distrib,
        ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum', ← hbalance]
      rw [← hpr]
      push_cast
      ring
  obtain ⟨e⟩ := (factor _ _ _ _ _ _ _ _ hsep).1
  obtain ⟨hu, ⟨w⟩⟩ := Nat.card_eq_one_iff_unique.mp hone
  let _ := uniqueOfSubsingleton w
  let e' := e.trans (Equiv.prodUnique _ _)
  exact ⟨hv, ⟨e'⟩, Nat.card_congr e', e'.nonempty_congr⟩

/-- A target with excess proportional to the base at a prescribed power. See `thm:directPower`. -/
theorem directPower (r t h : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t) (hh : 1 ≤ h) :
    let D := 8*t
    let m := D^h
    let q := 2*m + D
    0 < D ∧ 12*q = 24*m + 12*D ∧ Direct a b c t m q := by
  let D := 8*t
  have ht := sourceBound hs
  have hd : r < D := by unfold D; omega
  have hm : r ≤ D^h := hd.le.trans (Nat.le_self_pow (by omega) D)
  refine ⟨by omega, ?_, direct r t _ _ a b c hs hm ?_⟩
  · change 12*(2*D^h+D) = 24*D^h+12*D
    omega
  · change 2*(D^h-r) + D ≤ 2*D^h+D
    omega

/-- The direct reduction attains every rational slope above twenty-four. See `thm:directSlope`. -/
theorem directSlope (r t u v : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t)
    (hv : 0 < v) (hu : 24*v < u) :
    let D := 8*t
    let m := 12*v*D
    let q := u*D
    0 < m ∧ v*(12*q) = u*m ∧ Direct a b c t m q := by
  let D := 8*t
  have ht := sourceBound hs
  have hd : r < D := by unfold D; omega
  have hvd : D ≤ 12*v*D := by simpa using Nat.mul_le_mul_right D (by omega : 1 ≤ 12*v)
  have hu' := Nat.mul_le_mul_right D (show 24*v+1 ≤ u by omega)
  refine ⟨(lt_of_le_of_lt (Nat.zero_le r) hd).trans_le hvd, ?_, direct r t _ _ a b c hs (hd.le.trans hvd) ?_⟩
  · ring
  · change 2*(12*v*D-r) + D ≤ u*D
    have : 2*(12*v*D) + D ≤ u*D := by linarith
    omega

end Triples
