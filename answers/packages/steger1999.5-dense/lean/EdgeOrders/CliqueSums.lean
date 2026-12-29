module

public import EdgeOrders.CliqueFactor

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Cost

theorem harmonic (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ Ioc 0 m, 1/(t:ℝ) ≤ 1 + Real.log m := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
    have h := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/(m+1:ℝ) by positivity)
    rw [Real.log_div hp.ne' (by positivity),
      show (m:ℝ)/(m+1:ℝ)-1 = -(1/(m+1:ℝ)) by field_simp; ring] at h
    rw [sum_Ioc_succ_top (Nat.zero_le _), Nat.cast_succ]
    linarith

theorem squareTail (q m : ℕ) (hq : 1 ≤ q) :
    ∑ t ∈ Ioc q m, 1/(t:ℝ)^2 ≤ 1/(q:ℝ) := by
  rcases le_total m q with h|h
  · rw [Ioc_eq_empty_of_le h,sum_empty]
    positivity
  have hb : ∑ t ∈ Ioc q m, 1/(t:ℝ)^2 ≤ 1/(q:ℝ) - 1/(m:ℝ) := by
    induction m,h using Nat.le_induction with
    | base => simp
    | succ m h ih =>
      have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (hq.trans h)
      have hc : 1/(m+1:ℝ)^2 ≤ 1/(m:ℝ) - 1/(m+1:ℝ) := by
        field_simp
        linarith
      rw [sum_Ioc_succ_top h,Nat.cast_succ]
      linarith
  exact hb.trans (sub_le_self _ (by positivity))

theorem shift {q m : ℕ} (h : q ≤ m) (f : ℝ → ℝ) :
    ∑ t ∈ Ioc q m, f (t-q:ℝ) = ∑ u ∈ Ioc 0 (m-q), f (u:ℝ) := by
  refine sum_bij' (fun t _ => t-q) (fun u _ => u+q)
    (fun t ht => ?_) (fun u hu => ?_) (fun t ht => ?_) (fun u _ => ?_) (fun t ht => ?_)
  · simp only [mem_Ioc] at *
    omega
  · simp only [mem_Ioc] at *
    omega
  · exact Nat.sub_add_cancel (mem_Ioc.mp ht).1.le
  · omega
  rw [Nat.cast_sub (mem_Ioc.mp ht).1.le]

private theorem shifted (a k : ℕ) (ha : 1 ≤ a) :
    ∑ t ∈ Ioc 0 k, 1/((t:ℝ)*(a+t:ℝ)) ≤ (1+Real.log a)/(a:ℝ) := by
  have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
  have h : ∑ t ∈ Ioc 0 k, 1/(a+t:ℝ) = ∑ t ∈ Ioc a (a+k), 1/(t:ℝ) := by
    refine sum_bij' (fun t _ => a+t) (fun u _ => u-a)
      (fun t ht => ?_) (fun u hu => ?_) (fun t ht => ?_) (fun u hu => ?_) (fun t _ => ?_)
    · simp only [mem_Ioc] at *
      omega
    · simp only [mem_Ioc] at *
      omega
    · omega
    · exact Nat.add_sub_of_le (mem_Ioc.mp hu).1.le
    rw [Nat.cast_add]
  have hc := sum_Ioc_consecutive (fun t => 1/(t:ℝ)) (Nat.zero_le a) (Nat.le_add_right a k)
  have hu := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (le_refl (0:ℕ)) (Nat.le_add_left k a))
    (f := fun t : ℕ => 1/(t:ℝ)) (fun _ _ _ => by positivity)
  rw [le_div_iff₀ ha',sum_mul]
  have he : (∑ t ∈ Ioc 0 k, 1/((t:ℝ)*(a+t:ℝ)) * a) =
      ∑ t ∈ Ioc 0 k, (1/(t:ℝ)-1/(a+t:ℝ)) := by
    refine sum_congr rfl fun t ht => ?_
    have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp ht).1
    field_simp
    ring
  rw [he,sum_sub_distrib,h]
  linarith only [hu,hc,harmonic a ha]

private theorem near (K : ℕ) (hk : 1 ≤ K) :
    (∑ i ∈ Ioc 0 K, Real.log (1+(K:ℝ)^2/(i:ℝ)^2)) ≤ 4*K := by
  have hp : 0 < (K:ℝ) := Nat.cast_pos.mpr hk
  calc
    _ ≤ ∑ i ∈ Ioc 0 K, 2*(Real.log 2 + Real.log K - Real.log (i:ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      have h : 0 < (i:ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp hi).1
      have h' : (i:ℝ) ≤ K := by exact_mod_cast (mem_Ioc.mp hi).2
      have h1 : 1+(K:ℝ)^2/(i:ℝ)^2 ≤ (2*K/(i:ℝ))^2 := by
        field_simp
        nlinarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_div (by positivity) h.ne',
        Real.log_mul (by norm_num) hp.ne', Nat.cast_ofNat] at h2
      exact h2
    _ ≤ _ := by
      rw [← mul_sum, sum_sub_distrib, factorial_log_sum _ _ (Nat.zero_le _),
        sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
      have h1 := (factorialWindow K hk).1
      have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
      simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one] at *
      nlinarith

private theorem quadratic (K k : ℕ) (hk : 1 ≤ K) :
    (∑ i ∈ Ioc 0 k, Real.log (1+(K:ℝ)^2/(i:ℝ)^2)) ≤ 5*K := by
  have hp : 0 < (K:ℝ) := Nat.cast_pos.mpr hk
  have h1 := near K hk
  rcases le_total k K with h|h
  · refine (sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc le_rfl h) (fun _ _ _ => Real.log_nonneg
        (le_add_of_nonneg_right (by positivity)))).trans ?_
    linarith
  rw [← sum_Ioc_consecutive _ (Nat.zero_le K) h]
  have h2 : (∑ i ∈ Ioc K k, Real.log (1+(K:ℝ)^2/(i:ℝ)^2)) ≤ K := by
    calc
      _ ≤ ∑ i ∈ Ioc K k, (K:ℝ)^2 * (1/(i:ℝ)^2) := by
        refine sum_le_sum fun i _ => ?_
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1+(K:ℝ)^2/(i:ℝ)^2 by positivity),
          show (K:ℝ)^2 * (1/(i:ℝ)^2) = (K:ℝ)^2/(i:ℝ)^2 by ring]
      _ ≤ _ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (squareTail K k hk) (sq_nonneg (K:ℝ))).trans_eq
          (by field_simp)
  linarith

def fineError (n d m q : ℕ) (U W u : ℝ) : ℝ :=
  (1+2*((d:ℝ)/n)) * (W + (4*q+1)*((d:ℝ)/n)) * (1/(u*(4*q+u))) +
    (80*(q:ℝ)^2 + 4*d*(U+2*q))/m * (1/u)

theorem fine_nonneg (n d m q : ℕ) {U W u : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W) (hu : 0 ≤ u) :
    0 ≤ fineError n d m q U W u := by unfold fineError; positivity

theorem fine_sum (n d m q : ℕ) {U W : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hp : 1 ≤ q) (ht : q ≤ m) :
    (∑ t ∈ Ioc q m, Real.log (1 + fineError n d m q U W (t-q:ℝ))) ≤
      boundaryLoss n d m q U + cliqueTilt n d q * W := by
  refine le_trans (sum_le_sum (g := fun t : ℕ => fineError n d m q U W (t-q:ℝ))
    (fun i hi => ?_)) ?_
  · have h := fine_nonneg n d m q hU hW
      (sub_nonneg.mpr (Nat.cast_le.mpr (mem_Ioc.mp hi).1.le))
    linarith [Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one h)]
  rw [shift ht (fineError n d m q U W)]
  simp only [fineError, sum_add_distrib, ← mul_sum]
  have hh := shifted (4*q) (m-q) (by omega)
  push_cast at hh
  have hh' : ∑ i ∈ Ioc 0 (m-q), 1/(i:ℝ) ≤ 1+Real.log m := by
    refine (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl (Nat.sub_le m q))
      (fun _ _ _ => by positivity)).trans (harmonic m (by omega))
  unfold boundaryLoss cliqueTilt
  refine (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
    (mul_le_mul_of_nonneg_left hh' (by positivity))).trans_eq ?_
  ring

def coarseError (m q : ℕ) (W u : ℝ) : ℝ :=
  2*W/u^2 + 28*(q:ℝ)^2/(m*u)

theorem coarse_nonneg (m q : ℕ) {W u : ℝ} (hW : 0 ≤ W) (hu : 0 ≤ u) :
    0 ≤ coarseError m q W u := by unfold coarseError; positivity

private theorem quadratic_step (q m : ℕ) {W u : ℝ} (hW : 0 < W) (hu : 0 < u) (hm : 0 < m)
    (K : ℕ) (hK : 2*Real.sqrt W ≤ K) :
    Real.log (1 + coarseError m q W u) ≤
      Real.log (1 + (K:ℝ)^2/u^2) + 98*(q:ℝ)^4/((m:ℝ)^2*W) := by
  have hw : 4*W ≤ (K:ℝ)^2 := by
    nlinarith [Real.sq_sqrt hW.le,Real.sqrt_nonneg W]
  let a := 98*(q:ℝ)^4/((m:ℝ)^2*W)
  have ha : 0 ≤ a := by unfold a; positivity
  have h1 : 28*(q:ℝ)^2/(m*u) ≤ 2*W/u^2 + a := by
    unfold a
    field_simp
    nlinarith [sq_nonneg ((m:ℝ)*W-7*(q:ℝ)^2*u)]
  have h2 : 1 + coarseError m q W u ≤ (1 + (K:ℝ)^2/u^2)*(1+a) := by
    have hh := div_le_div_of_nonneg_right hw (sq_nonneg u)
    have hh' : 4*W/u^2 = 2*(2*W/u^2) := by ring
    unfold coarseError
    nlinarith [mul_nonneg (show 0 ≤ (K:ℝ)^2/u^2 by positivity) ha]
  have h3 := Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one
    (coarse_nonneg m q hW.le hu.le)) h2
  rw [Real.log_mul (by positivity) (by positivity)] at h3
  refine h3.trans (add_le_add le_rfl ?_)
  change Real.log (1+a) ≤ a
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+a by positivity)]

theorem coarse_sum (m q : ℕ) {W : ℝ} (hW : 0 < W) (hp : 1 ≤ q) (ht : q ≤ m) :
    (∑ t ∈ Ioc q m, Real.log (1 + coarseError m q W (t-q:ℝ))) ≤ coarseLoss m q W := by
  let K := ⌈2*Real.sqrt W⌉₊
  have hK : 1 ≤ K := Nat.ceil_pos.mpr (by positivity)
  have hK' : (K:ℝ) ≤ 2*Real.sqrt W+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hm : 0 < m := hp.trans ht
  rw [shift ht (fun u => Real.log (1 + coarseError m q W u))]
  refine le_trans (sum_le_sum (fun i hi => quadratic_step q m hW
    (Nat.cast_pos.mpr (mem_Ioc.mp hi).1) hm K (Nat.le_ceil _))) ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
  have hh : ((m-q:ℕ):ℝ) * (98*(q:ℝ)^4/((m:ℝ)^2*W)) ≤ 98*(q:ℝ)^4/(m*W) := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)).trans_eq ?_
    field_simp
  unfold coarseLoss
  exact add_le_add (by linarith only [hK',quadratic K (m-q) hK]) hh

end Cost

end EdgeOrders
