module

public import TuranTriples.Template

@[expose] public section

namespace TuranTriples

open Finset

/-- The neighbours of the ordered pair i,j in the relation of unblocked triples. -/
def mask (d : ℕ) (ok : Rule ℕ) (i j : ℕ) : ℕ :=
  (List.range d).foldr (fun k w => (w <<< 1) + (ok i j k).toNat) 0

theorem mask_bit {d x : ℕ} (ok : Rule ℕ) (i j : ℕ) (hx : x < d) :
    (mask d ok i j).testBit x = ok i j x := by
  let f := fun (k w : ℕ) => (w <<< 1) + (ok i j k).toNat
  have h (l : List ℕ) (a : ℕ) (ha : a < l.length) :
      (l.foldr f 0).testBit a = ok i j l[a] := by
    induction l generalizing a with
    | nil => simp at ha
    | cons y l ih =>
      rw [List.foldr_cons]
      dsimp only [f]
      cases a with
      | zero =>
        cases ho : ok i j y <;> simp [ho,Nat.testBit_zero, Nat.shiftLeft_eq, Nat.add_mod]
      | succ a =>
        simp only [List.getElem_cons_succ]
        rw [← ih a (by simpa using ha), Nat.testBit_succ]
        congr 1
        cases ok i j y <;> simp [f,Nat.shiftLeft_eq]; omega
  exact (h (List.range d) x (by simpa using hx)).trans (congrArg (ok i j) (List.getElem_range _))

def restrict (m : ℕ → ℕ → ℕ) (i : ℕ) (l : List ℕ) (w : ℕ) : ℕ :=
  l.foldr (fun j v => m j i &&& v) w

theorem restrict_bit {m : ℕ → ℕ → ℕ} {i x w : ℕ} {l : List ℕ}
    (hw : w.testBit x) (hl : ∀ j ∈ l, (m j i).testBit x) :
    (restrict m i l w).testBit x := by
  induction l with
  | nil => exact hw
  | cons j l ih =>
    simp only [List.forall_mem_cons] at hl
    exact (Nat.testBit_and ..).trans (Bool.and_eq_true_iff.mpr ⟨hl.1, ih hl.2⟩)

/-- Extend the chosen labels in nondecreasing order. A live bit in w
records a label still compatible with all pairs chosen so far. -/
def clear (d : ℕ) (m : ℕ → ℕ → ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | r+1, l, w => (List.range d).all fun i =>
    !w.testBit i || clear d m r (i :: l) (restrict m i l (w >>> i <<< i))

theorem clear_sound {n d : ℕ} {m : ℕ → ℕ → ℕ}
    {s : Finset (Fin n)} (f : Fin n → ℕ)
    (hd : ∀ i ∈ s, f i < d)
    (he : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      (m (f i) (f j)).testBit (f k))
    {t : Finset (Fin n)} (ht : t ⊆ s)
    {r : ℕ} {l : List ℕ} {w : ℕ}
    (hl : ∀ j ∈ l, ∃ i ∈ s, i ∉ t ∧ f i = j)
    (hw : ∀ i ∈ t, w.testBit (f i))
    (hc : clear d m r l w) : #t < r := by
  induction r generalizing l w t with
  | zero => simp [clear] at hc
  | succ r ih =>
    by_cases h : t.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image t f h
      rw [clear, List.all_eq_true] at hc
      have hchild := hc (f i) (List.mem_range.mpr (hd i (ht hi)))
      simp only [hw i hi, Bool.not_true, Bool.false_or] at hchild
      have hlt : #(t.erase i) < r := by
        refine ih ((erase_subset i t).trans ht) ?_ ?_ hchild
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨i,ht hi, notMem_erase _ _,rfl⟩
          · obtain ⟨j,hj,hjt,rfl⟩ := hl x hx
            exact ⟨j,hj, fun h' => hjt (mem_erase.mp h').2,rfl⟩
        · intro k hk
          obtain ⟨hki,hkt⟩ := mem_erase.mp hk
          apply restrict_bit
          · rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.add_sub_of_le (hmin k hkt)]
            exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (hmin k hkt), hw k hkt⟩
          · intro x hx
            obtain ⟨j,hj,hjt,rfl⟩ := hl x hx
            exact he j hj i (ht hi) k (ht hkt) (ne_of_mem_of_not_mem hi hjt).symm
              (ne_of_mem_of_not_mem hkt hjt).symm hki.symm
      rw [card_erase_of_mem hi] at hlt
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem certify {n d r : ℕ} {ok : Rule ℕ}
    {s : Finset (Fin n)} (f : Fin n → ℕ)
    (hd : ∀ i ∈ s, f i < d)
    (he : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      ok (f i) (f j) (f k))
    {w : ℕ} (hw : ∀ i ∈ s, w.testBit (f i))
    (hc : clear d (mask d ok) (r+1) [] w) : #s ≤ r := by
  apply Nat.le_of_lt_succ
  refine clear_sound f hd ?_ (Subset.refl _) (by simp) hw hc
  intro i hi j hj k hk hij hik hjk
  rw [mask_bit ok _ _ (hd k hk)]
  exact he i hi j hj k hk hij hik hjk

end TuranTriples
