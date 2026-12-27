module

public import SparseColours.Clock
public import SparseColours.Paths

/-! Mixed rising moments of the active-rank deletion chain. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

theorem rise_more (m k : ℕ) :
    m.ascFactorial (k+1) = (m+1).ascFactorial k * m := by
  induction k with
  | zero => simp [Nat.ascFactorial_succ]
  | succ k ih =>
    rw [Nat.ascFactorial_succ, ih, Nat.ascFactorial_succ]
    ring

theorem rise_split (m i j : ℕ) :
    m.ascFactorial (i+j) = (m+i).ascFactorial j * m.ascFactorial i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.ascFactorial_succ, ih, Nat.ascFactorial_succ]
    ring

theorem rise_rank (h l k : ℕ) :
    (l+1+k) * (∑ m ∈ Finset.range h, (m+1).ascFactorial k * m.choose l) =
      (l+1) * (h+1).ascFactorial k * h.choose (l+1) := by
  induction k generalizing h l with
  | zero =>
    have hx := rank_mass h l 0
    simp at hx
    simp [hx]
  | succ k ih =>
    have hs := rank_shift h l 0 (fun m => m.ascFactorial k)
    simp only [Nat.choose_zero_right, mul_one] at hs
    simp only [rise_more _ k]
    rw [hs, show l + 1 + (k+1) = l+1+1+k by omega,
      mul_left_comm _ (l+1), ih]
    have hc := Nat.add_one_mul_choose_eq h (l+1)
    calc
      _ = (l + 1) * (h+2).ascFactorial k *
            ((h+1).choose (l+1+1) * (l+1+1)) := by ring
      _ = _ := by rw [← hc]; ring

theorem rise_expect (h a k : ℕ) (ha : 0 < a) (hh : a ≤ h) :
    ∑ m ∈ Finset.range h, (m.choose (a-1) : ℝ) / (h.choose a : ℝ) *
        ((m+1).ascFactorial k : ℝ) =
      ((h+1).ascFactorial k : ℝ) * (a / ((a:ℝ) + k)) := by
  have hc : 0 < (h.choose a : ℝ) := by exact_mod_cast Nat.choose_pos hh
  have hnat := rise_rank h (a-1) k
  rw [show a-1+1 = a by omega] at hnat
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sum] at hcast
  simp_rw [div_mul_eq_mul_div, mul_comm (_ : ℝ) (((_+1).ascFactorial k : ℕ) : ℝ)]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  field_simp
  rw [mul_comm, hcast]
  ring

theorem allowed_mono (steps : List (ℕ × ℕ)) {g h : ℕ} (hg : allowed g steps) (hle : g ≤ h) :
    allowed h steps := by
  cases steps with
  | nil => exact trivial
  | cons step steps =>
    obtain ⟨a, k⟩ := step
    rw [allowed] at hg ⊢
    exact ⟨hg.1,hg.2.1.trans hle,hg.2.2⟩

theorem chain_moments (h : ℕ) (steps : List (ℕ × ℕ)) (hp : allowed h steps) :
    chainMoment h steps = ((h+1).ascFactorial (degreeSum steps) : ℝ) * chainProduct steps := by
  induction steps generalizing h with
  | nil => simp [chainMoment, degreeSum, chainProduct]
  | cons step steps ih =>
    obtain ⟨a, k⟩ := step
    rw [allowed] at hp
    obtain ⟨ha, hh, rest⟩ := hp
    rw [chainMoment, degreeSum, chainProduct]
    have he (m : ℕ) :
        (m.choose (a-1) : ℝ) / (h.choose a : ℝ) *
          ((m+1+degreeSum steps).ascFactorial k : ℝ) * chainMoment m steps =
        (m.choose (a-1) : ℝ) / (h.choose a : ℝ) *
          ((m+1).ascFactorial (degreeSum steps + k) : ℝ) * chainProduct steps := by
      by_cases hm : a-1 ≤ m
      · rw [ih m (allowed_mono steps rest hm), rise_split, Nat.cast_mul]
        ring
      · simp [Nat.choose_eq_zero_of_lt (not_le.mp hm)]
    simp_rw [he]
    rw [← Finset.sum_mul, rise_expect h a _ ha hh, Nat.cast_add]
    ring

end

end SparseColours
