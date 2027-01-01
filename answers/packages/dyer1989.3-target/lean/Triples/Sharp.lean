module

public import Triples.Endpoint
public import Triples.Factor
public import Triples.Matching

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {r s p t m q : ℕ} {a b c : Fin r → ℤ}

/-- A distinct numerical matching source has room for the normalization offsets. -/
lemma sourceBound (h : Source a b c t) : 9*r + 3 ≤ 2*t := by
  obtain ⟨hr, hi, hb, hs⟩ := h
  let v := Sum.elim a (Sum.elim b c)
  have hc : Fintype.card (Fin r ⊕ Fin r ⊕ Fin r) = 3*r := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hl (i) : 1 ≤ v i := by
    rcases i with i | i | i <;> have := hb i <;> simp [v] <;> omega
  have hw := packing v (3*r) 1 hc hi hl
  simp only [v, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← add_assoc, hs] at hw
  push_cast at hw
  suffices 9*(r : ℤ) + 3 ≤ 2*(t : ℤ) by omega
  apply (mul_le_mul_iff_of_pos_left (show 0 < (r : ℤ) by omega)).mp
  linarith

private lemma slotBounds (h : Function.Injective a) (ht : 0 < t)
    (hb : ∀ i, 0 < a i ∧ a i < t) :
    Function.Injective (slot (s := oddSize r) a) ∧ bounded t (slot (s := oddSize r) a) := by
  constructor
  · intro i j he
    have hs := oddSizeCases r
    unfold slot at he
    split_ifs at he with hi hj hj
    · exact Fin.ext (congrArg (@Fin.val r) (h he))
    · exact False.elim ((hb ⟨i.val, hi⟩).1.ne' he)
    · exact False.elim ((hb ⟨j.val, hj⟩).1.ne he)
    · apply Fin.ext
      omega
  · intro i
    unfold slot
    split
    · exact ⟨(hb _).1.le, (hb _).2⟩
    · omega

lemma shellInjective {I D : Type} {f : I → ℤ} {x y z : D → ℤ} {Q t : ℤ}
    (h : Separated f Q t x y z) (hf : Function.Injective f)
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z) :
    Function.Injective (shell f Q x y z) := by
  obtain ⟨hq, h₁, h₂, h₃, h₄⟩ := h
  have hb (i : D) := And.intro (h₁ i) (And.intro (h₂ i) (h₃ i))
  rintro (i | i | i | i) (j | j | j | j) he
  all_goals
    first | have hi := h₄ i | have hi := hb i
    first | have hj := h₄ j | have hj := hb j
    simp only [shell] at he
    try omega
  · rw [hf he]
  · rw [hx (by omega : x i = x j)]
  · rw [hy (by omega : y i = y j)]
  · rw [hz (by omega : z i = z j)]

private lemma shellValid {f : Fin (3*p) → ℤ} {x y z : Fin s → ℤ} {Q t : ℤ}
    (hm : p+s = m) (ht : 0 ≤ t) (h : Separated f Q t x y z)
    (hf : Function.Injective f) (hx : Function.Injective x) (hy : Function.Injective y)
    (hz : Function.Injective z) (hF : ∑ i, f i = (p : ℤ)*(12*Q))
    (hB : (∑ i, x i) + (∑ i, y i) = ∑ i, z i) :
    ValidList (shell f Q x y z) m (12*Q) := by
  refine ⟨?_, shellInjective h hf hx hy hz, ?_, ?_⟩
  · simp only [Item, Fintype.card_sum, Fintype.card_fin]
    omega
  · intro i
    have := shellBounds ht h i
    omega
  · subst m
    simp only [Fintype.sum_sum_type, shell, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hF, ← hB]
    push_cast
    ring

private lemma uniqueFactor {A B C : Type} (he : Nonempty (A ≃ B × C)) (hb : Nat.card B = 1) :
    Nonempty (A ≃ C) := by
  obtain ⟨e⟩ := he
  obtain ⟨hs, ⟨b⟩⟩ := Nat.card_eq_one_iff_unique.mp hb
  let _ := uniqueOfSubsingleton b
  exact ⟨e.trans (Equiv.uniqueProd C B)⟩

private lemma countRatio {A B C : Type} [Finite B] (e : A ≃ C × B) (hb : Nonempty B) :
    0 < Nat.card B ∧ Nat.card A = Nat.card C * Nat.card B ∧
    Nat.card A / Nat.card B = Nat.card C ∧ (Nonempty A ↔ Nonempty C) := by
  have hpos := Nat.card_pos_iff.mpr ⟨hb, inferInstance⟩
  have hprod := (Nat.card_congr e).trans (Nat.card_prod _ _)
  refine ⟨hpos, hprod, ?_, ?_⟩
  · rw [hprod, Nat.mul_div_cancel _ hpos]
  · rw [e.nonempty_congr, nonempty_prod]
    exact and_iff_left hb

/-- Explicit normalized counting and decision reduction in the separated interval. See `thm:sharp`. -/
theorem sharp (r t m q : ℕ) (a b c : Fin r → ℤ) (h : Source a b c t)
    (hm : 8*t ≤ m) (he : m % 2 = 0) (hq : 3*m + 16*t ≤ 2*q) :
    Sharp a b c t m q := by
  have hsize := sourceBound h
  obtain ⟨hr, hi, hb, hs⟩ := h
  have ht : 0 < t := by omega
  let s := oddSize r
  let p := m-s
  let f := centred p (4*(q : ℤ))
  let d := fun i => (t : ℤ) - c i
  have hcases : s = r+1 ∨ s = r := oddSizeCases r
  have hsodd : s % 2 = 1 := by unfold s oddSize; split <;> omega
  have hp : p % 2 = 1 := by unfold p; omega
  have hps : p+s = m := by unfold p; omega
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
  obtain ⟨hia, hba⟩ := slotBounds ha ht (fun i => by have := hb i; omega)
  obtain ⟨hib, hbb⟩ := slotBounds hbi ht (fun i => by have := hb i; omega)
  obtain ⟨hid, hbd⟩ := slotBounds hd ht (fun i => by have := hb i; unfold d; omega)
  have sumSlots :
      (∑ i : Fin s, slot a i) + (∑ i : Fin s, slot b i) = ∑ i : Fin s, slot d i := by
    unfold s
    rw [slotTotal, slotTotal, slotTotal]
    simp only [d, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hmid (i : Fin (3*p)) :
      3*(q : ℤ) + 8*t < f i ∧ f i < 6*(q : ℤ) - 8*t := by
    unfold f centred
    omega
  have sepA : Separated f q t (slot (s := s) a) (slot b) (slot d) :=
    ⟨by omega, hba, hbb, hbd, hmid⟩
  have hi₀ : Function.Injective (index s) := by
    intro i j e
    apply Fin.ext
    unfold index at e
    omega
  have hi₂ : Function.Injective (fun i => 2*index s i) := by
    intro i j e
    apply hi₀
    change 2 * index s i = 2 * index s j at e
    omega
  have hb₀ : bounded t (index s) := fun i => by unfold index; omega
  have hb₂ : bounded t (fun i => 2*index s i) := by
    intro i
    dsimp [index]
    omega
  have sepB : Separated f q t (index s) (index s) (fun i => 2*index s i) :=
    ⟨by omega, hb₀, hb₀, hb₂, hmid⟩
  obtain ⟨hfi, hsum, hsol⟩ := filler p (4*q) hp
  rw [show 3*(4*(q : ℤ)) = 12*q by ring] at hsum hsol
  refine ⟨shellValid hps (by omega) sepA hfi hia hib hid hsum sumSlots,
    shellValid hps (by omega) sepB hfi hi₀ hi₀ hi₂ hsum ?_, ?_⟩
  · rw [← mul_sum, two_mul]
  · obtain ⟨eA⟩ := (factor _ _ _ _ _ _ _ _ sepA).1
    obtain ⟨eB⟩ := uniqueFactor (factor _ _ _ _ _ _ _ _ sepB).1 (normal s)
    obtain ⟨eP⟩ := adjunction r a b d (fun i => (hb i).1) (fun i => (hb i).2.2.1)
    let e := eA.trans (Equiv.prodCongr eP eB.symm)
    exact ⟨⟨e⟩, countRatio e (eB.nonempty_congr.mpr hsol)⟩

/-- Taking an arbitrary positive integer power gives a sublinear excess for powers above one. See `thm:power`. -/
theorem power (r t h : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t) (hh : 1 ≤ h) :
    let D := 8*t
    let m := D^h
    let q := 3*m/2 + D
    0 < D ∧ D % 2 = 0 ∧ 12*q = 18*m + 12*D ∧ Sharp a b c t m q := by
  let D := 8*t
  have ht := sourceBound hs
  have hd : 0 < D := by unfold D; omega
  have he : D % 2 = 0 := by unfold D; omega
  have hm : D^h % 2 = 0 := by rw [Nat.pow_mod, he, zero_pow (by omega : h ≠ 0)]; rfl
  refine ⟨hd, he, ?_, sharp r t _ _ a b c hs (Nat.le_self_pow (by omega) D) hm ?_⟩
  · change 12*(3*D^h/2+D) = 18*D^h+12*D
    omega
  · change 3*D^h + 16*t ≤ 2*(3*D^h/2+D)
    omega

/-- Every rational slope above eighteen has an exact integer specialization. See `thm:slope`. -/
theorem slope (r t u v : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t)
    (hv : 0 < v) (hu : 18*v < u) :
    let D := 8*t
    let m := 12*v*D
    let q := u*D
    0 < m ∧ v*(12*q) = u*m ∧ Sharp a b c t m q := by
  let D := 8*t
  have ht := sourceBound hs
  have hd : 0 < D := by unfold D; omega
  have hvd : D ≤ 12*v*D := by simpa using Nat.mul_le_mul_right D (by omega : 1 ≤ 12*v)
  have hu' := Nat.mul_le_mul_right D (show 18*v+1 ≤ u by omega)
  have hm : (12*v*D) % 2 = 0 := by rw [Nat.mul_mod, show 12*v % 2 = 0 by omega]; simp
  refine ⟨lt_of_lt_of_le hd hvd, ?_, sharp r t _ _ a b c hs hvd hm ?_⟩
  · ring
  · change 3*(12*v*D) + 16*t ≤ 2*(u*D)
    have : 16*t = 2*D := by unfold D; omega
    rw [this]
    linarith

end Triples
