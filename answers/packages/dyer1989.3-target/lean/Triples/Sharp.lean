module

public import Triples.Attainable
public import Triples.Factor
public import Triples.Matching

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {r p t m : ℕ} {a b c : Fin r → ℤ}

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

private lemma shellInjective {I D : Type} {f : I → ℤ} {x y z : D → ℤ} {T t : ℤ}
    (h : Separated f T t x y z) (hf : Function.Injective f)
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z) :
    Function.Injective (shell f T x y z) := by
  obtain ⟨ht, hT, h₁, h₂, h₃, h₄⟩ := h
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

variable {I : Type} [Fintype I] {f : I → ℤ} {T : ℤ}

private lemma shellValid {x y z : Fin r → ℤ} {t : ℤ}
    (hm : p+r = m) (h : Separated f T t x y z)
    (hv : ValidList f p T) (hx : Function.Injective x) (hy : Function.Injective y)
    (hz : Function.Injective z) (hB : (∑ i, x i) + (∑ i, y i) = ∑ i, z i) :
    ValidList (shell f T x y z) m T := by
  obtain ⟨hc, hf, _, hF⟩ := hv
  refine ⟨?_, shellInjective h hf hx hy hz, shellBounds h, ?_⟩
  · simp only [Item, Fintype.card_sum, hc, Fintype.card_fin]
    omega
  · subst m
    simp only [Fintype.sum_sum_type, shell, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hF, ← hB]
    push_cast
    ring

lemma sourceShell (h : Source a b c t) (hm : p+r = m)
    (hT : 24*(t : ℤ) ≤ T - 3*(T/4))
    (hv : ValidList f p T) (hb : ∀ i, T/4 + 8*t < f i ∧ f i < T - 2*(T/4) - 8*t) :
    let d := fun i => (t : ℤ) - c i
    Separated f T t a b d ∧ ValidList (shell f T a b d) m T := by
  let d := fun i => (t : ℤ) - c i
  have ht := sourceBound h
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
  have hsep : Separated f T t a b d := by
    refine ⟨by omega, hT, ?_, ?_, ?_, hb⟩
    · intro i; have := hbounds i; omega
    · intro i; have := hbounds i; omega
    · intro i; have := hbounds i; unfold d; omega
  refine ⟨hsep, shellValid hm hsep hv ha hbi hd ?_⟩
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private lemma normalShell (h : Source a b c t) (hm : p+r = m)
    (hT : 24*(t : ℤ) ≤ T - 3*(T/4))
    (hv : ValidList f p T) (hb : ∀ i, T/4 + 8*t < f i ∧ f i < T - 2*(T/4) - 8*t) :
    let z := fun i => 2*index r i
    Separated f T t (index r) (index r) z ∧
      ValidList (shell f T (index r) (index r) z) m T := by
  have hsize := sourceBound h
  have hi : Function.Injective (index r) := by
    intro i j e
    apply Fin.ext
    unfold index at e
    omega
  have hi₂ : Function.Injective (fun i => 2*index r i) := by
    intro i j e
    apply hi
    change 2 * index r i = 2 * index r j at e
    omega
  have hb₀ : bounded t (index r) := fun i => by unfold index; omega
  have hb₂ : bounded t (fun i => 2*index r i) := by
    intro i
    dsimp [index]
    omega
  have hsep : Separated f T t (index r) (index r) (fun i => 2*index r i) :=
    ⟨by omega, hT, hb₀, hb₀, hb₂, hb⟩
  refine ⟨hsep, shellValid hm hsep hv hi hi hi₂ ?_⟩
  rw [← mul_sum, two_mul]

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

/-- A common middle list gives the matching count by exact division. See `thm:sharp`. -/
theorem sharp (r t m : ℕ) (T : ℤ) (a b c : Fin r → ℤ) (h : Source a b c t)
    (hm : r < m) (hT : 18*((m-r : ℕ) : ℤ) + 6 + 12*(8*t) ≤ T + 3*(T%4)) :
    Sharp a b c t m T := by
  let p := m-r
  have hm' : p+r = m := Nat.sub_add_cancel hm.le
  have ht : 24*(t : ℤ) ≤ T - 3*(T/4) := by omega
  obtain ⟨hv, hb, sol⟩ := middle p T (8*t) (by omega) hT
  obtain ⟨sa, va⟩ := sourceShell h hm' ht hv hb
  obtain ⟨sb, vb⟩ := normalShell h hm' ht hv hb
  obtain ⟨eA⟩ := (factor _ _ _ _ _ _ _ _ sa).1
  obtain ⟨eB⟩ := uniqueFactor (factor _ _ _ _ _ _ _ _ sb).1 (normal r)
  let e := eA.trans (Equiv.prodCongr (Equiv.refl _) eB.symm)
  exact ⟨va, vb, ⟨e⟩, countRatio e (eB.nonempty_congr.mpr ⟨_, sol⟩)⟩

end Triples
