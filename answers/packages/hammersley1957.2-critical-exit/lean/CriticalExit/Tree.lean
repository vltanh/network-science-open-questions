module

public import CriticalExit.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

/-- A distribution on continuations with the survival-ratio bound. -/
theorem continuation {A : Type*} (s : Finset A) {w P H : A → ℝ} {h : ℝ}
    (hp : 0 < h) (hH : ∀ y ∈ s, 0 < H y) (hP : ∀ y ∈ s, 0 ≤ P y)
    (hn : ∑ y ∈ s, P y = 1) (hw : ∀ y ∈ s, P y * h ≤ w y * H y) :
    1 + Real.log h - ∑ y ∈ s, P y * Real.log (H y) ≤ ∑ y ∈ s, w y := by
  calc
    _ = ∑ y ∈ s, P y * (1 + Real.log h - Real.log (H y)) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hn, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun y hy => ?_
      have h0 := hH y hy
      have k := Real.log_le_sub_one_of_pos (div_pos hp h0)
      rw [Real.log_div hp.ne' h0.ne'] at k
      refine le_trans (mul_le_mul_of_nonneg_left (show 1 + Real.log h - Real.log (H y) ≤
        h / H y by linarith) (hP y hy)) ?_
      rw [← mul_div_assoc]
      exact (div_le_iff₀ h0).mpr (hw y hy)

lemma shift_sum (f : ℕ → ℝ) (k n : ℕ) :
    ∑ i ∈ range n, f (i+k) =
      ∑ i ∈ range n, f i + ∑ i ∈ range k, f (i+n) - ∑ i ∈ range k, f i := by
  have a := sum_range_add f n k
  have b := sum_range_add f k n
  rw [Nat.add_comm k n] at b
  simp_rw [Nat.add_comm _ k, Nat.add_comm _ n]
  linarith

theorem time_lower {D H : ℕ → ℝ} {r : ℕ} (neg : ∀ i, H i ≤ 0)
    (h : ∀ i, 1 + H i - H (i+r) ≤ D i) (m : ℕ) :
    (m : ℝ) + ∑ i ∈ range r, H i ≤ ∑ i ∈ range m, D i := by
  have k := sum_le_sum (s := range m) fun i _ => h i
  rw [sum_sub_distrib, sum_add_distrib, shift_sum H r m, sum_const, card_range, nsmul_eq_mul,
    mul_one] at k
  have j := sum_nonpos (s := range r) (fun i _ => neg (i+m))
  linarith

lemma unit_shift (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range m, f (i+1) = ∑ i ∈ range m, f i + f m - f 0 := by
  simpa using shift_sum f 1 m

/-- The contribution through the parent telescopes against the excluded child. -/
theorem cancellation {D S : ℕ → ℕ → ℝ} {p : ℝ}
    (hp : 0 ≤ p) (hd : ∀ i, D 0 i = 1)
    (bound : ∀ k, ∃ b, ∀ i, D k i ∈ Set.Icc (0 : ℝ) b ∧ S k i ∈ Set.Icc (0 : ℝ) b)
    (base : ∀ i, S 1 (i+1) = D 1 (i+1) + p)
    (step : ∀ k i, S (k+2) (i+1) + p^2 * D k (i+1) = D (k+2) (i+1) + p * S (k+1) i)
    (k : ℕ) :
    ∃ C : ℝ, ∀ m : ℕ, (∑ i ∈ range m, D (k+1) i) + p * ∑ i ∈ range m, D k i ≤
      (∑ i ∈ range m, S (k+1) i) + C := by
  induction k with
  | zero =>
    obtain ⟨b,hb⟩ := bound 1
    refine ⟨b + D 1 0, fun m => ?_⟩
    have h := sum_congr (s₁ := range m) rfl fun i _ => base i
    rw [sum_add_distrib, unit_shift, unit_shift, sum_const, card_range, nsmul_eq_mul] at h
    simp only [hd, sum_const, card_range, nsmul_eq_mul, mul_one]
    linarith [(hb m).1.1,(hb m).2.2,(hb 0).2.1]
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨b,hb⟩ := bound (k+2)
    obtain ⟨a,ha⟩ := bound k
    refine ⟨b + D (k+2) 0 + p^2*a + p*C, fun m => ?_⟩
    have h := sum_congr (s₁ := range m) rfl fun i _ => step k i
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      unit_shift, unit_shift, unit_shift] at h
    have e := mul_le_mul_of_nonneg_left (hC m) hp
    linarith [(hb m).1.1,(hb m).2.2,(hb 0).2.1,
      mul_le_mul_of_nonneg_left (ha m).1.2 (sq_nonneg p),
      mul_nonneg (sq_nonneg p) (ha 0).1.1]

lemma drop_constant {a b C : ℝ} (h : ∀ m : ℕ, m * a ≤ (m : ℝ) * b + C) : a ≤ b := by
  by_contra! k
  obtain ⟨m,hm⟩ := exists_nat_gt (C / (a-b))
  have h' := (div_lt_iff₀ (sub_pos.mpr k)).mp hm
  linarith [h m]

theorem simple_tree {D S : ℕ → ℕ → ℝ} {H : ℕ → ℝ} {p M : ℝ}
    (hp : 0 ≤ p) (hd : ∀ i, D 0 i = 1)
    (bound : ∀ k, ∃ b, ∀ i, D k i ∈ Set.Icc (0 : ℝ) b ∧ S k i ∈ Set.Icc (0 : ℝ) b)
    (base : ∀ i, S 1 (i+1) = D 1 (i+1) + p)
    (step : ∀ k i, S (k+2) (i+1) + p^2 * D k (i+1) = D (k+2) (i+1) + p * S (k+1) i)
    (neg : ∀ i, H i ≤ 0) (h : ∀ k i, 1 + H i - H (i+k) ≤ D k i)
    (k : ℕ) (top : ∀ i, S (k+1) i ≤ M) : 1 + p ≤ M := by
  obtain ⟨C,hC⟩ := cancellation hp hd bound base step k
  refine drop_constant (C := C - ∑ i ∈ range (k+1), H i - p * ∑ i ∈ range k, H i)
    (fun m => ?_)
  have u := sum_le_sum (s := range m) fun i _ => top i
  rw [sum_const, card_range, nsmul_eq_mul] at u
  linarith [hC m, time_lower neg (h (k+1)) m,
    mul_le_mul_of_nonneg_left (time_lower neg (h k) m) hp]

/-- A block in which every path has weight at most b < 1 forces a uniform gap.
The numerical loss c accounts for the reverse traversal and possible extensions. -/
theorem bundle_tree {D S : ℕ → ℕ → ℝ} {H : ℕ → ℝ} {c b M : ℝ} {n L : ℕ}
    (hc : 0 ≤ c) (hcb : c*b ≤ 1) (neg : ∀ i, H i ≤ 0)
    (h : ∀ k i, 1 + H i - H (i+k) ≤ D k i)
    (shift : ∀ i, D n (i+L) + c * (D (n+L) i - b * D n (i+L)) ≤ S n (i+L))
    (top : ∀ i, S n i ≤ M) : 1 + c*(1-b) ≤ M := by
  have late : ∀ i, 1 + H (i+L) - H (i+n+L) ≤ D n (i+L) := by
    intro i
    rw [show i+n+L = i+L+n by omega]
    exact h n (i+L)
  refine drop_constant (C := -(1-c*b)*(∑ i ∈ range n, H (i+L)) -
    c * ∑ i ∈ range (n+L), H i) (fun m => ?_)
  have u := sum_le_sum (s := range m) fun i _ => (shift i).trans (top (i+L))
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_sub_distrib, ← mul_sum] at u
  linarith [mul_le_mul_of_nonneg_left (time_lower neg (h (n+L)) m) hc,
    mul_le_mul_of_nonneg_left (time_lower (H := fun i => H (i+L))
      (D := fun i => D n (i+L)) (fun i => neg (i+L)) late m) (sub_nonneg.mpr hcb)]

/-- Grouping continuations according to a truncated endpoint. -/
theorem truncate {A B : Type*} (s : Finset A) (t : Finset B) (f : A → B)
    (w : A → ℝ) (u : B → ℝ) {c : ℝ} (into : ∀ i ∈ s, f i ∈ t)
    (fibres : ∀ j ∈ t, c * (∑ i ∈ s with f i = j, w i) ≤ u j) :
    c * ∑ i ∈ s, w i ≤ ∑ j ∈ t, u j := by
  have he : ∑ j ∈ t, ∑ i ∈ s with f i = j, w i = ∑ i ∈ s, w i := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    simp [into i hi]
  rw [← he, mul_sum]
  exact sum_le_sum fibres

end CriticalExit
