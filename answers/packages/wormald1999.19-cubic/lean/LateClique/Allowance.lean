module

public import LateClique.Charge

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d r e j J : ℕ} {E U : EdgeSet k} {p : Fin k × Fin k}


lemma allowance_nonneg (he : Target d E) (hu : U ⊆ E) (J j : ℕ) :
    0 ≤ allowance d J E U j := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rw [allowance_eq]
    apply add_nonneg (div_nonneg (charge_pos d j he hu).le (by positivity))
    exact mul_nonneg (factor_pos _ _ _ _).le
      (sum_nonneg fun p hp => ih _ (erase_ssubset hp) ((erase_subset _ _).trans hu))

lemma allowance_step (hd : 3 ≤ d) (he : Target d E) (hu : U ⊆ E)
    (hJ : 1 ≤ J) (hj : J < j) :
    allowance d J E U j + charge d E U j / j / (j-1:ℝ) ≤ allowance d J E U (j-1) := by
  have hj' : 1 < (j:ℝ) := by exact_mod_cast (show 1 < j by omega)
  have h1 : 0 < (j:ℝ)-1 := by linarith
  have h2 : 0 < (j:ℝ) := by linarith
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have hsum :
        (∑ p ∈ U, (allowance d J E (U.erase p) j +
          charge d E (U.erase p) j / j / (j-1:ℝ))) ≤
        ∑ p ∈ U, allowance d J E (U.erase p) (j-1) :=
      sum_le_sum fun p hp => ih _ (erase_ssubset hp) ((erase_subset _ _).trans hu)
    rw [sum_add_distrib] at hsum
    simp only [div_eq_mul_inv,← sum_mul] at hsum
    rw [allowance_eq,allowance_eq d J E U (j-1),Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hc := div_le_div_of_nonneg_right (charge_step hd he hu hj) h1.le
    have hs := mul_le_mul_of_nonneg_left hsum (factor_pos d k J #U).le
    have hi : charge d E U j / j + charge d E U j / j / (j-1:ℝ) =
        charge d E U j / (j-1:ℝ) := by field_simp; ring
    simp only [div_eq_mul_inv] at hi hc ⊢
    linarith

open Filter Topology

lemma increment_small {Q h : ℕ → ℝ} (hQ : ∀ n, 0 ≤ Q n)
    (hstep : ∀ n ≥ 1, Q n ≤ Q (n-1)+h n)
    (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Q n / n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (div_nonneg (hQ n) (by positivity))
  intro b hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hh.eventually_le_const (by linarith : 0 < b/2))
  have hbound (n : ℕ) (hn : N ≤ n) : Q n ≤ Q N + n*(b/2) := by
    induction n,hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ n hn ih =>
      have h := hstep (n+1) (by omega)
      rw [Nat.add_sub_cancel] at h
      push_cast
      linarith [hN (n+1) (by omega)]
  obtain ⟨M,hM⟩ := exists_nat_gt (Q N/(b/2))
  apply eventually_atTop.mpr
  refine ⟨max N (M+1),?_⟩
  intro n hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm : Q N/(b/2) < (n:ℝ) := hM.trans_le (by exact_mod_cast (show M ≤ n by omega))
  rw [div_lt_iff₀ (by positivity : 0 < b/2)] at hm
  rw [div_lt_iff₀ hn0]
  linarith [hbound n (by omega)]

lemma small_sum {I : Type} (s : Finset I) {f : I → ℕ → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun j => ∑ i ∈ s, f i j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum (f := f) (a := fun _ => (0:ℝ)) s h

lemma charge_small (hd : 3 ≤ d) (he : Target d E) (hu : U ⊆ E) :
    Tendsto (fun j : ℕ => charge d E U j / j) atTop (𝓝 0) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    apply increment_small (fun j => (charge_pos _ _ he hu).le)
      (fun j hj => charge_step hd he hu (J := 0) (j := j) hj)
    have h := small_sum U (f := fun p j => charge d E (U.erase p) j / j)
      (fun p hp => ih _ (erase_ssubset hp) ((erase_subset _ _).trans hu))
    simpa only [div_eq_mul_inv,← sum_mul,mul_assoc,mul_zero] using
      h.const_mul (factor d k 0 #U)

lemma allowance_small (hd : 3 ≤ d) (he : Target d E) (hu : U ⊆ E) :
    Tendsto (fun j : ℕ => allowance d j E U j) atTop (𝓝 0) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have h := small_sum U (f := fun p j => allowance d j E (U.erase p) j)
      (fun p hp => ih _ (erase_ssubset hp) ((erase_subset _ _).trans hu))
    have h' := (charge_small hd he hu).add (h.const_mul (factor d k 0 #U))
    rw [mul_zero,add_zero] at h'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
      (fun j => allowance_nonneg he hu _ _)
    intro j
    dsimp
    rw [allowance_eq]
    exact add_le_add le_rfl <| mul_le_mul_of_nonneg_right (factor_le _ _ _ (Nat.zero_le _))
      (sum_nonneg fun p _ => allowance_nonneg he ((erase_subset p _).trans hu) _ _)

lemma error_small (hd : 3 ≤ d) (he : Target d E) :
    Tendsto (fun J => tailError d J E J) atTop (𝓝 0) := by
  have h := small_sum E (f := fun p j => allowance d j E (E.erase p) j)
    (fun p _ => allowance_small hd he (erase_subset p E))
  simpa [tailError] using h.div_const 2

end LateClique
