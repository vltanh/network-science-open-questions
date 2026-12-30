module

public import MayerRatios.Defs

@[expose] public section

namespace MayerRatios.Threshold.Band

open Finset
open scoped Classical
noncomputable section

variable {J : ℕ → ℕ → ℝ}

/-- A walk starting at zero cannot pass its step count. -/
lemma support (hs : ∀ i j, J i j = J j i) (hb : ∀ i j, i+1 < j → J i j = 0)
    {n j : ℕ} (h : n < j) : firstColumn J n j = 0 := by
  induction n generalizing j with
  | zero => simp [firstColumn,h.ne']
  | succ n ih =>
    rw [firstColumn]
    refine sum_eq_zero fun k _ => ?_
    rcases lt_or_ge n k with hk|hk
    · exact mul_eq_zero_of_right _ (ih hk)
    rw [hs,hb _ _ (by omega),zero_mul]

/-- Replace the row-dependent summation limit by a common truncation. -/
lemma row (hs : ∀ i j, J i j = J j i) (hb : ∀ i j, i+1 < j → J i j = 0)
    {n d : ℕ} (h : n < d) (i : ℕ) :
    firstColumn J (n+1) i = ∑ k ∈ range d, J i k * firstColumn J n k := by
  rw [firstColumn]
  rcases le_total (i+2) d with hd|hd
  · refine sum_subset (range_mono hd) fun k _ hk => ?_
    simp only [mem_range,not_lt] at hk
    rw [hb i k (by omega),zero_mul]
  symm
  refine sum_subset (range_mono hd) fun k _ hk => ?_
  simp only [mem_range,not_lt] at hk
  rw [support hs hb (h.trans_le hk),mul_zero]

lemma transfer (hs : ∀ i j, J i j = J j i) (hb : ∀ i j, i+1 < j → J i j = 0)
    {n m d : ℕ} (hn : n < d) (hm : m < d) :
    (∑ i ∈ range d, firstColumn J (n+1) i * firstColumn J m i) =
      ∑ i ∈ range d, firstColumn J n i * firstColumn J (m+1) i := by
  simp only [row hs hb hn,row hs hb hm,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs j i]
  ring

/-- The first coordinate of a power is a finite Gram product. -/
lemma gram (hs : ∀ i j, J i j = J j i) (hb : ∀ i j, i+1 < j → J i j = 0)
    {n m d : ℕ} (h : n+m < d) :
    firstColumn J (n+m) 0 =
      ∑ i ∈ range d, firstColumn J n i * firstColumn J m i := by
  induction n generalizing m with
  | zero =>
    have hd : 0 < d := by omega
    simp [firstColumn,hd]
  | succ n ih =>
    rw [transfer hs hb (by omega) (by omega),← ih (by omega)]
    rw [show n.succ + m = n + (m+1) by omega]

/-- Symmetric tridiagonal powers have nonnegative Hankel squares. -/
lemma nonneg (hs : ∀ i j, J i j = J j i) (hb : ∀ i j, i+1 < j → J i j = 0)
    {M : ℕ → ℝ} (hM : ∀ n, firstColumn J n 0 = M n) (k : ℕ) (c : Fin k → ℝ) :
    0 ≤ hankel M k c := by
  have he (i j : Fin k) : M (i.val+j.val) =
      ∑ m ∈ range (2*k), firstColumn J i.val m * firstColumn J j.val m := by
    rw [← hM]
    exact gram hs hb (by omega)
  suffices h : hankel M k c =
      ∑ m ∈ range (2*k), (∑ i : Fin k, c i * firstColumn J i.val m)^2 from
    h.symm ▸ sum_nonneg (fun _ _ => sq_nonneg _)
  simp only [hankel,he,sq,sum_mul,mul_sum]
  rw [sum_comm (s := range (2*k))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun j _ => ?_
  ring

end
end MayerRatios.Threshold.Band
