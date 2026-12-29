module

public import Frieze.Comparison

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Frieze

variable {X I : Type}

/-- A truncated sine vector is a positive supersolution on every shorter path. See `lem:sine`. -/
theorem sine {m n : ℕ} (hm : 2 ≤ m) (hn : n+1 ≤ m) :
    Ground n (2 * Real.cos (Real.pi / m))
      (fun i => Real.sin (((i : ℝ)+1) * (Real.pi / m))) := by
  intro i hi
  let t := Real.pi / (m : ℝ)
  let a := ((i : ℝ)+1)*t
  let w : Vec := fun j => Real.sin (((j : ℝ)+1)*t)
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht : 0 < t := div_pos Real.pi_pos hm'
  have ht' : (m : ℝ) * t = Real.pi := mul_div_cancel₀ _ hm'.ne'
  have htop : a + t ≤ Real.pi := by
    have hi' : (i : ℝ)+2 ≤ m := by exact_mod_cast (show i+2 ≤ m by omega)
    unfold a
    linarith [mul_le_mul_of_nonneg_right hi' ht.le]
  have ha : 0 < a := by unfold a; positivity
  have left : leftVal w i = Real.sin (a-t) := by
    unfold a
    cases i with
    | zero => simp [leftVal]
    | succ i =>
      simp only [leftVal, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, w, Nat.cast_succ]
      congr 1
      ring
  have right : trim n w (i+1) ≤ Real.sin (a+t) := by
    by_cases h : i+1 < n
    · simp only [trim, h, ↓reduceIte, w, a, Nat.cast_succ]
      apply le_of_eq
      congr 1
      ring
    simp only [trim, h, ↓reduceIte]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) htop
  refine ⟨Real.sin_pos_of_pos_of_lt_pi ha (by linarith : a < Real.pi), ?_⟩
  change leftVal w i + trim n w (i+1) ≤ 2 * Real.cos t * Real.sin a
  refine (add_le_add (le_of_eq left) right).trans_eq ?_
  rw [Real.sin_sub, Real.sin_add]
  ring

private theorem centered (n : ℕ) (x : Vec) (hz : ∑ j ∈ range (n+1), x j = 0) :
    ∀ i ≤ n, x i = bd n (fun j => ∑ a ∈ range (j+1), x a) i := by
  intro i hi
  have r : trim n (fun j => ∑ a ∈ range (j+1), x a) i = ∑ a ∈ range (i+1), x a := by
    rcases hi.eq_or_lt with h|h
    · subst i; simp [trim, hz]
    simp [trim,h]
  have l : leftVal (fun j => ∑ a ∈ range (j+1), x a) i = ∑ a ∈ range i, x a := by
    cases i <;> simp [leftVal]
  rw [bd, r, l, sum_range_succ]
  ring

/-- The maximal chord size determines the sharp form comparison. See `thm:optimal`. -/
theorem optimal {I : Type} [Fintype I] {m : ℕ} (hm : 2 ≤ m)
    (n : I → ℕ) (x : I → Vec) (hn : ∀ i, n i+1 ≤ m)
    (hz : ∀ i, ∑ j ∈ range (n i+1), x i j = 0) :
    let c := 2 * Real.cos (Real.pi / m)
    0 ≤ c ∧ c < 2 ∧
    (2-c) * (∑ i, mass2 (n i+1) (x i)) ≤ ∑ i, mass2 (n i) (jump (x i)) ∧
    (∑ i, mass2 (n i) (jump (x i))) ≤ (2+c) * (∑ i, mass2 (n i+1) (x i)) := by
  let c := 2 * Real.cos (Real.pi / m)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  have ht : 0 < Real.pi / m := by positivity
  have ht' : Real.pi / m ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm'
  have hc : 0 ≤ c := by
    have h := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) ht'
    exact mul_nonneg (by norm_num) h
  have hc' : c < 2 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl ht' ht
    rw [Real.cos_zero] at h
    unfold c
    linarith
  exact ⟨hc, hc', aggregate n x (fun i j => ∑ a ∈ range (j+1), x i a)
    (fun _ j => Real.sin (((j : ℝ)+1) * (Real.pi / m))) hc hc'
    (fun i => sine hm (hn i)) (fun i => centered (n i) (x i) (hz i))⟩

end Frieze
