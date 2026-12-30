module

public import ClusterLaw.Analytic

@[expose] public section
open Finset
open Filter PowerSeries
open scoped Classical
noncomputable section

namespace ClusterLaw


open Topology

private def exits (a : ℝ) (k : ℕ) : ℝ := a*k*weight a k

private theorem factor {a : ℝ} (ha : 0 ≤ a) :
    (1 - mk (weight a)) * (1 - mk (exits a)) = 1-X := by
  have h := (solution a ha _).mpr rfl
  have he : mk (exits a) = C a * euler (mk (weight a)) := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_mk,coeff_C_mul,euler_coeff,coeff_mk,exits,mul_assoc]
  rw [he]
  unfold equation at h
  linear_combination -h

private def geom : ℝ⟦X⟧ := mk (fun _ => 1)

private theorem geometric : geom * (1-X) = 1 := by
  refine PowerSeries.ext fun n => ?_
  rw [mul_comm,sub_mul,one_mul,map_sub,geom,coeff_mk,PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_mk,ite_eq_right (by omega),sub_self]

private theorem renewal_series {a : ℝ} (ha : 0 ≤ a) :
    mk (tail a) = 1 + mk (exits a) * mk (tail a) := by
  have he : mk (tail a) = geom * (1 - mk (weight a)) := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_mk,mul_sub,mul_one,map_sub,geom,coeff_mk,PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk,one_mul,tail]
    congr 1
    simpa using (sum_range_reflect (weight a) (n+1)).symm
  have h : mk (tail a) * (1 - mk (exits a)) = 1 := by
    rw [he,mul_assoc,factor ha,geometric]
  linear_combination h

/-- The finite-size tail is a renewal sequence for the extinction law. See `lem:renewal`. -/
theorem renewal (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    tail a n = (if n = 0 then 1 else 0) +
      ∑ p ∈ antidiagonal n, (a*p.1*weight a p.1)*tail a p.2 := by
  have h := congrArg (coeff n) (renewal_series ha)
  simp only [map_add,PowerSeries.coeff_one,PowerSeries.coeff_mul,coeff_mk,exits] at h
  exact h

/-- The matrix entries form a subprobability law. See `prop:probability`. -/
theorem probability (a : ℝ) (ha : 0 < a) :
    (∀ n, 0 ≤ tail a n) ∧ Summable (weight a) ∧ (∑' n, weight a n) ≤ 1 := by
  have hw := (moment a ha).1
  have ht (n : ℕ) : 0 ≤ tail a n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [renewal a ha.le]
      refine add_nonneg (by split <;> simp) (sum_nonneg fun p hp => ?_)
      have := mem_antidiagonal.mp hp
      by_cases h : p.1 = 0
      · simp [h]
      exact mul_nonneg (mul_nonneg (by positivity) (hw p.1)) (ih _ (by omega))
  have h (n : ℕ) : ∑ i ∈ range n, weight a i ≤ 1 := by
    cases n with
    | zero => simp
    | succ n => exact sub_nonneg.mp (ht n)
  have hs := summable_of_sum_range_le hw h
  exact ⟨ht,hs,le_of_tendsto hs.hasSum.tendsto_sum_nat (.of_forall h)⟩

private def U (a : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), tail a i
private def V (a : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), (i:ℝ)*weight a i
private def chi (a : ℝ) : ℝ := ∑' i : ℕ, (i:ℝ)*weight a i

private theorem accumulated {a : ℝ} (ha : 0 < a) (n : ℕ) :
    U a n = 1 + ∑ i ∈ range (n+1), exits a i * U a (n-i) := by
  have hu : mk (U a) = mk (tail a) * geom := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_mk,geom,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [U]
  have h : mk (U a) = geom + mk (exits a) * mk (U a) := by
    rw [hu]
    conv_lhs => lhs; rw [renewal_series ha.le]
    rw [add_mul,one_mul,mul_assoc]
  have he := congrArg (coeff n) h
  rw [geom,map_add,coeff_mk,coeff_mk,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  simpa only [coeff_mk] using he

private theorem residue (a : ℝ) (n : ℕ) :
    U a n = V a n + (n+1:ℝ)*tail a n := by
  induction n with
  | zero => simp [U,V]
  | succ n ih =>
    unfold U V at *
    rw [sum_range_succ _ (n+1),sum_range_succ _ (n+1),ih]
    have h : tail a (n+1) = tail a n - weight a (n+1) := by
      rw [tail,tail,sum_range_succ _ (n+1)]
      ring
    rw [h,Nat.cast_succ]
    ring

private theorem exitBound {a : ℝ} (ha : 0 < a) (n : ℕ) :
    U a (n+1) ≤ 1 + a*V a (n+1)*U a n := by
  have hr := (probability a ha).1
  rw [accumulated ha (n+1)]
  gcongr
  unfold V
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases h : i = 0
  · simp [exits,h]
  rw [exits,mul_assoc a]
  have hi := (moment a ha).1 i
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono (show n+1-i+1 ≤ n+1 by omega)) (fun j _ _ => hr j)) (by positivity)

private theorem sums {a : ℝ} (ha : 0 < a) :
    Tendsto (V a) atTop (𝓝 (chi a)) ∧ (∀ n, 0 ≤ V a n ∧ V a n ≤ chi a) := by
  obtain ⟨hw,hs,_⟩ := moment a ha
  have hn (n : ℕ) : 0 ≤ (n:ℝ)*weight a n := mul_nonneg (by positivity) (hw n)
  exact ⟨hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1), fun n =>
    ⟨sum_nonneg (fun i _ => hn i),hs.sum_le_tsum _ (fun i _ => hn i)⟩⟩

private theorem nonnegU {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 ≤ U a n :=
  sum_nonneg fun i _ => (probability a ha).1 i

private theorem firstU (a : ℝ) : U a 0 = 1 := by
  simp [U,tail,weight,transfer]

private theorem smallRoot {a p : ℝ} (ha : 0 < a) (hp : p ≤ 1/2)
    (he : p*(1-p) = a) : a*chi a ≤ p := by
  have hv (n : ℕ) : V a n ≤ U a n := by
    rw [residue]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) ((probability a ha).1 n))
  have hb (n : ℕ) : a*U a n ≤ p := by
    induction n with
    | zero => rw [firstU]; nlinarith [sq_nonneg p]
    | succ n ih =>
      have h₁ := mul_le_mul_of_nonneg_left (exitBound ha n) ha.le
      have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left (hv (n+1)) ha.le) ih
        (mul_nonneg ha.le (nonnegU ha n)) (mul_nonneg ha.le (nonnegU ha (n+1)))
      apply le_of_mul_le_mul_right _ (show 0 < 1-p by linarith)
      linarith only [h₁,h₂,he]
  exact le_of_tendsto ((sums ha).1.const_mul a)
    (.of_forall fun n => (mul_le_mul_of_nonneg_left (hv n) ha.le).trans (hb n))

private theorem finiteTail {a : ℝ} (ha : 0 < a) (h : a*chi a < 1) :
    Summable (tail a) := by
  have hd : 0 < 1 - a*chi a := by linarith
  have hc : 0 ≤ chi a := ((sums ha).2 0).1.trans ((sums ha).2 0).2
  have hb (n : ℕ) : U a n ≤ 1/(1-a*chi a) := by
    induction n with
    | zero =>
      rw [firstU,le_div_iff₀ hd]
      linarith [mul_nonneg ha.le hc]
    | succ n ih =>
      have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left ((sums ha).2 (n+1)).2 ha.le) ih
        (nonnegU ha n) (mul_nonneg ha.le hc)
      apply (exitBound ha n).trans
      calc
        _ ≤ 1 + a*chi a*(1/(1-a*chi a)) := by gcongr
        _ = _ := by field_simp; ring
  refine summable_of_sum_range_le ((probability a ha).1) (c := 1/(1-a*chi a)) fun n => ?_
  cases n with
  | zero => simp only [range_zero,sum_empty]; positivity
  | succ n => exact hb n

private theorem finiteIdentity {a : ℝ} (ha : 0 < a) (h : a*chi a < 1) :
    (a*chi a)*(1-a*chi a) = a := by
  have hs := finiteTail ha h
  have ht : Tendsto (U a) atTop (𝓝 (∑' i, tail a i)) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hw := (moment a ha).1
  have hu : (∑' i, tail a i) = chi a := by
    apply le_antisymm
    · refine le_of_tendsto ht (.of_forall fun m => ?_)
      have hlimit := (tendsto_const_nhds (x:=U a m)).sub
        (hs.tendsto_atTop_zero.const_mul (m+1:ℝ))
      simp only [mul_zero,sub_zero] at hlimit
      refine le_of_tendsto hlimit ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      change U a m - (m+1:ℝ)*tail a n ≤ _
      have hsub := sum_le_sum_of_subset_of_nonneg (f:=fun j => tail a j-tail a n)
        (range_mono (Nat.succ_le_succ hn)) (fun j hj _ => sub_nonneg.mpr
          (sub_le_sub_left (sum_le_sum_of_subset_of_nonneg
            (range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hj))))
              (fun k _ _ => hw k)) 1))
      rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card_range,card_range,
        nsmul_eq_mul,nsmul_eq_mul,Nat.cast_succ,Nat.cast_succ] at hsub
      change U a m - _ ≤ U a n - _ at hsub
      linarith only [hsub,residue a n,((sums ha).2 n).2]
    exact le_of_tendsto_of_tendsto' (sums ha).1 ht (fun n => by
      rw [residue]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) ((probability a ha).1 _)))
  have he : Summable (exits a) := by
    unfold exits
    simpa only [mul_assoc] using ((moment a ha).2.1.mul_left a)
  have hn : Summable (fun n => ‖exits a n‖) := he.congr (fun n =>
    (Real.norm_of_nonneg (show 0 ≤ exits a n by unfold exits; have := hw n; positivity)).symm)
  have hn' : Summable (fun n => ‖tail a n‖) :=
    hs.congr fun n => (Real.norm_of_nonneg ((probability a ha).1 n)).symm
  have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn hn'
  have hsm : Summable (fun n => ∑ p ∈ antidiagonal n, exits a p.1 * tail a p.2) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hn hn').of_norm
  have hrec := tsum_congr (L := SummationFilter.unconditional ℕ) (renewal a ha.le)
  change (∑' i, tail a i) = ∑' n : ℕ, ((if n = 0 then (1:ℝ) else 0) +
    ∑ p ∈ antidiagonal n, exits a p.1*tail a p.2) at hrec
  have h0 : Summable (fun n : ℕ => if n = 0 then (1:ℝ) else 0) :=
    (hasSum_ite_eq 0 1).summable
  have hsum : ∑' n, exits a n = a * chi a := by simp only [exits,mul_assoc,tsum_mul_left,chi]
  rw [h0.tsum_add hsm,tsum_ite_eq 0 (fun _=> (1:ℝ)),←hmul,hsum,hu] at hrec
  linear_combination a*hrec

/-- The total absorption probability and the finite susceptibility. See `thm:extinction`. -/
theorem extinction (a : ℝ) (ha : 0 < a) :
    a * (∑' k : ℕ, (k:ℝ)*weight a k) =
      if a ≤ 1/4 then (1 - Real.sqrt (1-4*a))/2 else 1 := by
  change a*chi a = _
  split
  next h =>
    set p := (1 - Real.sqrt (1-4*a))/2
    have hp : p ≤ 1/2 := by unfold p; linarith [Real.sqrt_nonneg (1-4*a)]
    have he : p*(1-p) = a := by
      unfold p
      nlinarith [Real.sq_sqrt (show 0 ≤ 1-4*a by linarith)]
    have hm := smallRoot ha hp he
    have hs := finiteIdentity ha (by linarith : a*chi a < 1)
    by_contra hne
    have hl := hm.lt_of_ne hne
    nlinarith only [he,hs,mul_pos (sub_pos.mpr hl) (show 0 < 1-p-a*chi a by linarith)]
  next h =>
    have hm : a*chi a ≤ 1 := (moment a ha).2.2
    by_contra hne
    have hs := finiteIdentity ha (hm.lt_of_ne hne)
    nlinarith [sq_nonneg (a*chi a-1/2)]

end ClusterLaw
