module

public import TuranTriples.Patterns

@[expose] public section

namespace TuranTriples

open Finset

abbrev Weights := ℕ → ℕ
abbrev Label (w : Weights) (m : ℕ) :=
  Σ i : Colour, Fin (w i) × Fin m

variable {w : Weights} {m : ℕ}

def draw (g : Pattern) (x y z : Label w m) : Bool :=
  g x.1 y.1 z.1 (x.2.2 != y.2.2) (y.2.2 != z.2.2) (x.2.2 != z.2.2)

def core (x y z : Label w m) : Bool := draw pattern x y z

theorem row_sym : ∀ i j : Colour, ∀ p : Bool, red i j p = red j i p := by decide +kernel

theorem arrow_sym (i j k : ℕ) (p : Bool) :
    arrow i j k p = arrow j i k p := by
  by_cases h : i = j
  · rw [h]
  by_cases h₁ : i < 11 ∧ j < 11
  · simp only [arrow, h₁]
    cases inC i <;> cases inC j <;> rfl
  · have h₂ : ¬ (j < 11 ∧ i < 11) := fun h' => h₁ h'.symm
    simp only [arrow, ite_eq_right h₁, ite_eq_right h₂]
    grind

theorem rainbow_left (i j k : ℕ) : rainbow i j k = rainbow j i k := by
  simp [rainbow]
  grind

theorem rainbow_right (i j k : ℕ) : rainbow i j k = rainbow i k j := by
  simp [rainbow]
  grind

theorem pattern_left (i j k : Colour) (p q r : Bool) :
    pattern i j k p q r = pattern j i k p r q := by
  simp only [pattern, row_sym j i p, arrow_sym (j : ℕ) i k, rainbow_left (j : ℕ) i k]
  have hi : (j : ℕ) < 11 ∧ (i : ℕ) < 11 ∧ (k : ℕ) < 11 ↔
      (i : ℕ) < 11 ∧ (j : ℕ) < 11 ∧ (k : ℕ) < 11 := by tauto
  rw [if_congr hi rfl rfl]
  split
  · cases red i j p <;> cases red j k q <;> cases red i k r <;> simp
  · have hv : ((j.val == i.val) && (i.val == k.val)) =
        ((i.val == j.val) && (j.val == k.val)) := by grind
    rw [hv]
    grind

theorem pattern_right (i j k : Colour) (p q r : Bool) :
    pattern i j k p q r = pattern i k j r q p := by
  simp only [pattern, row_sym k j q, arrow_sym (k : ℕ) j i, rainbow_right (i : ℕ) k j]
  have hi : (i : ℕ) < 11 ∧ (k : ℕ) < 11 ∧ (j : ℕ) < 11 ↔
      (i : ℕ) < 11 ∧ (j : ℕ) < 11 ∧ (k : ℕ) < 11 := by tauto
  rw [if_congr hi rfl rfl]
  split
  · cases red i j p <;> cases red j k q <;> cases red i k r <;> simp
  · have hv : ((i.val == k.val) && (k.val == j.val)) =
        ((i.val == j.val) && (j.val == k.val)) := by grind
    rw [hv]
    grind

theorem core_symm : Symm (core (w := w) (m := m)) where
  left x y z := by
    unfold core draw
    rw [pattern_left]
    congr 1
    exact bne_comm
  right x y z := by
    unfold core draw
    rw [pattern_right]
    congr 1
    exact bne_comm


variable {n : ℕ} {s : Finset (Fin n)} {f : Fin n → Label w m}

def meets (f : Fin n → Label w m) (s : Finset (Fin n)) : Bool :=
  decide (∃ i ∈ s, (f i).1.val = 6)

theorem variable_pair (he : Avoids core f s) (hc : meets f s)
    {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hf : free (f i).1 (f j).1) : ((f i).2.2 != (f j).2.2) = true := by
  obtain ⟨k,hk,hk'⟩ := of_decide_eq_true hc
  have hcase : ∀ a b : Bool,
      pattern 3 5 6 false a b ∧ pattern 5 3 6 false a b := by decide
  simp only [free, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hf
  have hik : i ≠ k := by grind
  have hjk : j ≠ k := by grind
  have h := he i hi j hj k hk hij hik hjk
  unfold core draw at h
  generalize ((f j).2.2 != (f k).2.2) = u at h
  generalize ((f i).2.2 != (f k).2.2) = v at h
  rw [hk'] at h
  cases ha : ((f i).2.2 != (f j).2.2) with
  | true => rfl
  | false =>
    rw [ha] at h
    rcases hf with h' | h'
    · rw [h'.1,h'.2,(hcase _ _).1] at h
      contradiction
    · rw [h'.1,h'.2,(hcase _ _).2] at h
      contradiction

theorem red_fixed {i j : ℕ} {p : Bool} (h : free i j → p) :
    red i j p = red i j true := by
  unfold red
  cases hf : free i j with
  | false => rfl
  | true => rw [h hf]

theorem avoids_allowed (he : Avoids core f s) :
    ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      allowed (meets f s) (f i).1 (f j).1 (f k).1 := by
  intro i hi j hj k hk hij hik hjk
  unfold allowed
  apply Bool.or_eq_true_iff.mpr
  by_cases hb : (!meets f s &&
      (free (f i).1 (f j).1 || free (f j).1 (f k).1 || free (f i).1 (f k).1)) = true
  · exact Or.inr hb
  left
  have h₁ := red_fixed (i := (f i).1.val) (j := (f j).1.val)
    (p := (f i).2.2 != (f j).2.2) fun h =>
      variable_pair he (by grind) hi hj hij h
  have h₂ := red_fixed (i := (f j).1.val) (j := (f k).1.val)
    (p := (f j).2.2 != (f k).2.2) fun h =>
      variable_pair he (by grind) hj hk hjk h
  have h₃ := red_fixed (i := (f i).1.val) (j := (f k).1.val)
    (p := (f i).2.2 != (f k).2.2) fun h =>
      variable_pair he (by grind) hi hk hik h
  have h := he i hi j hj k hk hij hik hjk
  unfold core draw pattern at h
  simp only [h₁,h₂,h₃] at h
  exact congrArg Bool.not h

theorem start_bit {d : ℕ} (hd : d = 11 ∨ d = 14)
    (hm : ∀ i ∈ s, (f i).1.val < d) :
    ∀ i ∈ s, (start d (meets f s)).testBit (f i).1.val := by
  have hr : ∀ x : Colour, ∀ b : Bool,
      (x.val = 6 → b = true) →
      (x.val < 11 → (start 11 b).testBit x.val) ∧ (start 14 b).testBit x.val := by
    decide +kernel
  intro i hi
  have ha : (f i).1.val = 6 → meets f s = true :=
    fun h => decide_eq_true ⟨i,hi,h⟩
  rcases hd with rfl | rfl
  · exact (hr _ _ ha).1 (hm i hi)
  · exact (hr _ _ ha).2

theorem core_four (h : ∀ i : Colour, i.val ≥ 11 → w i = 0) :
    Capacity (core (w := w) (m := m)) 4 := by
  intro n f s he
  have hd : ∀ i ∈ s, (f i).1.val < 11 := by
    intro i _
    by_contra! h'
    have h0 := (f i).2.1.isLt
    have h1 := h (f i).1 h'
    omega
  exact certify (fun i => (f i).1.val) hd (avoids_allowed he)
    (start_bit (Or.inl rfl) hd) (clear_five (meets f s))

theorem core_five : Capacity (core (w := w) (m := m)) 5 := by
  intro n f s he
  have hd : ∀ i ∈ s, (f i).1.val < 14 := fun i _ => (f i).1.isLt
  exact certify (fun i => (f i).1.val) hd (avoids_allowed he)
    (start_bit (Or.inr rfl) hd) (clear_six (meets f s))

end TuranTriples
