module

public import LastCycles.SpanBound

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {d n m l r I y S M g : ℕ} {z : Bins l y}

def powerTail (l M : ℕ) : ℝ := 1 / (1+(M:ℝ))^l

lemma powerTail_pos (l M : ℕ) : 0 < powerTail l M := by unfold powerTail; positivity

lemma power_telescopes (hl : 2 ≤ l) (M : ℕ) :
    powerTail l M ≤ 2 * (powerTail (l-1) M - powerTail (l-1) (M+1)) := by
  let x := 1+(M:ℝ)
  have hx : 1 ≤ x := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hx' := zero_lt_one.trans_le hx
  have h : x / (x+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hr : (x/(x+1))^(l-1) ≤ x/(x+1) :=
    pow_le_of_le_one (by positivity) h (by omega)
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)] at hr
  have hh : 2*x^(l-1) * x ≤ (2*x-1)*(x+1)^(l-1) := by
    have hh' := mul_le_mul_of_nonneg_right hr
      (show 0 ≤ 2*x-1 by linarith)
    apply le_of_mul_le_mul_right _ (show 0 < x by positivity)
    have hm := mul_le_mul_of_nonneg_right (show 2*x*x ≤ (x+1)*(2*x-1) by nlinarith)
      (show 0 ≤ x^(l-1) by positivity)
    linarith
  unfold powerTail
  rw [Nat.cast_add,Nat.cast_one,← add_assoc]
  change 1 / x^l ≤ 2 * (1/x^(l-1)-1/(x+1)^(l-1))
  rw [show x^l = x^(l-1)*x from by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  field_simp
  linarith

lemma power_sum (hl : 2 ≤ l) (hs : S ≤ y) :
    ∑ M ∈ Ico S y, powerTail l M ≤ 2*powerTail (l-1) S := by
  have h (i : ℕ) : powerTail l i ≤ 2*(powerTail (l-1) i - powerTail (l-1) (i+1)) :=
    power_telescopes hl i
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [← mul_sum,sum_sub_distrib,← neg_sub,← sum_sub_distrib]
  rw [sum_Ico_sub _ hs]
  linarith [powerTail_pos (l-1) y]

def totalPrice (d m l : ℕ) : ℝ :=
  3 * (unitPrice d m)^l * (2*spanConstant l)

def fitsScale (l I y S : ℕ) : Prop :=
  S ≤ y ∧ (1+(I:ℝ))^l * powerTail l y ≤ powerTail (l-1) S

lemma sum_peak (hl : 2 ≤ l) (hs : fitsScale l I y S) (d m : ℕ) :
    (∑ M ∈ Icc S y, peakCost d m I y M^l) ≤
      3 * (unitPrice d m)^l * powerTail (l-1) S := by
  have hi' : Icc S y = insert y (Ico S y) := by
    ext i
    simp only [mem_Icc,mem_insert,mem_Ico]
    have := hs.1
    omega
  rw [hi',sum_insert (by simp)]
  have hi (M : ℕ) (h : M ∈ Ico S y) :
      peakCost d m I y M^l = (unitPrice d m)^l * powerTail l M := by
    rw [peakCost,lateFactor,ite_eq_right (mem_Ico.mp h).2.ne,mul_one,div_pow,powerTail]
    ring
  rw [sum_congr rfl hi,← mul_sum,peakCost,lateFactor,ite_eq_left rfl,div_pow,mul_pow]
  have h := pow_nonneg (unitPrice_nonneg d m) l
  have h₁ := mul_le_mul_of_nonneg_left hs.2 h
  have h₂ := mul_le_mul_of_nonneg_left (power_sum hl hs.1) h
  simp only [powerTail,div_eq_mul_inv] at h₁ h₂ ⊢
  linarith

lemma totalPrice_nonneg (d m l : ℕ) : 0 ≤ totalPrice d m l := by
  have hp := unitPrice_nonneg d m
  have hs := spanConstant_pos l
  unfold totalPrice
  positivity

lemma bin_sum (hd : 1 ≤ d) (hn : 0 < n) (hl : 2 ≤ l)
    (hy : n * poisson d ((y:ℝ)+1) ≤ 40 * (I:ℝ))
    (hs : fitsScale l I y S) (m : ℕ) :
    (∑ z : Bins l y with S ≤ peak z, binCost d m n z) ≤
      totalPrice d m l * powerTail (l-1) S := by
  let A := univ.filter (fun z : Bins l y => S ≤ peak z)
  have h (z : Bins l y) (hz : z ∈ A) : peak z ∈ Icc S y :=
    mem_Icc.mpr ⟨(mem_filter.mp hz).2,peak_le z⟩
  rw [← sum_fiberwise_of_maps_to h (binCost d m n)]
  refine (sum_le_sum (fun M _ => fixed_peak hd hn hy m M (A.filter fun z => peak z = M)
    (fun z hz => (mem_filter.mp hz).2))).trans ?_
  rw [← sum_mul,totalPrice,mul_right_comm _ _ (powerTail _ _)]
  exact mul_le_mul_of_nonneg_right (sum_peak hl hs _ _)
    (mul_nonneg (by norm_num) (spanConstant_pos l).le)

lemma all_bins (hd : 1 ≤ d) (hn : 0 < n) (hl : 2 ≤ l)
    (hy : n * poisson d ((y:ℝ)+1) ≤ 40 * (I:ℝ))
    (hs : fitsScale l I y 0) (m : ℕ) :
    ∑ z : Bins l y, binCost d m n z ≤ totalPrice d m l := by
  simpa [powerTail] using bin_sum hd hn hl hy hs m

end LastCycles
