module

public import LocalStop.Channel

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LocalStop

variable {V : Type}

private lemma damp (d : ℝ) (hd : 8 ≤ d) :
    1/2 ≤ 1-4/d ∧ 1-4/d ≤ 1 := by
  have a : 0 < d := by linarith
  have h : 4/d ≤ 1/2 := by rw [div_le_iff₀ a]; linarith
  have h' : 0 ≤ 4/d := by positivity
  constructor <;> linarith

/-- Positive sign correlation down every branch of the hidden tree. See `lem:path`. -/
theorem path (d : ℝ) (hd : 8 ≤ d) (n : ℕ) :
    (1-4/d)^n ≤ pathBias d n ∧
    (1-4/d)*pathBias d n ≤ pathBias d (n+1) := by
  have hx := (damp d hd).1
  have hp : 0 < 1-4/d := by linarith
  have h0 : 0 < d := by linarith
  induction n with
  | zero =>
    simp only [pow_zero, pathBias, mul_one]
    exact ⟨le_rfl, sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) h0.le) _⟩
  | succ n ih =>
    have h' : (1-4/d)^(n+1) ≤ pathBias d (n+1) := by
      rw [pow_succ']
      exact le_trans (mul_le_mul_of_nonneg_left ih.1 hp.le) ih.2
    refine ⟨h', ?_⟩
    have p : 0 ≤ pathBias d (n+1) := le_trans (by positivity) h'
    have t : 0 ≤ pathBias d n := le_trans (by positivity) ih.1
    have t' : pathBias d n ≤ 2*pathBias d (n+1) := by
      nlinarith [ih.2]
    have div : 4/d ≤ 1 := by rw [div_le_iff₀ h0]; linarith
    have e : (4/d)*d = 4 := div_mul_cancel₀ _ h0.ne'
    rw [pathBias, le_div_iff₀ (by linarith : 0 < d-1)]
    linarith [congrArg (fun b : ℝ => b*pathBias d (n+1)) e,
      mul_le_mul_of_nonneg_right div p]

/-- A small signed expectation forces the cost parameter above one half. See `thm:budget`. -/
theorem budget (V : Type) [Fintype V] (w : V → ℝ) (k : V → ℕ)
    (d ε t : ℝ) (L : ℕ) (hd : 8 ≤ d) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i * pathBias d (k i) ≤ ε)
    (ht : 1 - t - ε ≤ ∑ i, if k i ≤ L then w i else 0)
    (he : 4*ε ≤ (1-4/d)^L) : 1/2 ≤ t := by
  let r := 1-4/d
  have hr : 0 < r := by
    have b := (damp d hd).1
    unfold r
    linarith
  have h1 : r ≤ 1 := (damp d hd).2
  have hL : 0 < r^L := by positivity
  have hL' : r^L ≤ 1 := pow_le_one₀ hr.le h1
  have hb : r^L * (1-t-ε) ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_left ht hL.le) ?_
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) hs
    intro i _
    have hi := (path d hd (k i)).1
    split
    next hk =>
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_of_le_one hr.le h1 hk) hi) (hw i)
    next =>
      rw [mul_zero]
      exact mul_nonneg (hw i) (le_trans (pow_nonneg hr.le _) hi)
  change 4*ε ≤ r^L at he
  have hε : ε ≤ 1/4 := by linarith
  apply le_of_mul_le_mul_left _ hL
  nlinarith

end LocalStop
