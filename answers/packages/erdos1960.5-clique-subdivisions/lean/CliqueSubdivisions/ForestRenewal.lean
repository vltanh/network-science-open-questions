module

public import CliqueSubdivisions.ArmsCount

/-! For a fixed number of internal edges the degree sum is prescribed.
Successive partial sums of positive degrees can visit this value at most once. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Simplicity

variable {r : ℝ} {m n s d k : ℕ}

def expo (r : ℝ) := Real.exp r - 1 - r

lemma expo_lower (hr : 0 ≤ r) : r^2/2 ≤ expo r := by
  have h := Real.sum_le_exp_of_nonneg hr 3
  norm_num [sum_range_succ] at h
  unfold expo
  linarith

lemma expo_nonneg (hr : 0 ≤ r) : 0 ≤ expo r :=
  (by positivity : (0:ℝ) ≤ r^2/2).trans (expo_lower hr)

def step (r : ℝ) (j : Fin k) := (r^(j.val+2) / (j.val+2).factorial) / expo r

lemma step_times (hr : 0 ≤ r) (j : Fin k) :
    expo r * step r j = r^(j.val+2) / (j.val+2).factorial := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simp [step,expo]
  have hp := lt_of_lt_of_le (show (0:ℝ) < r^2/2 by positivity) (expo_lower hr)
  rw [step,mul_div_cancel₀ _ hp.ne']

lemma step_nonneg (hr : 0 ≤ r) (j : Fin k) : 0 ≤ step r j :=
  div_nonneg (by positivity) (expo_nonneg hr)

lemma step_sum (hr : 0 ≤ r) (k : ℕ) : (∑ j : Fin k, step r j) ≤ 1 := by
  by_cases h : r = 0
  · simp [step,h]
  have hp := lt_of_lt_of_le (show (0:ℝ) < r^2/2 by positivity) (expo_lower hr)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum,mul_one]
  simp_rw [step_times hr]
  have he := Real.sum_le_exp_of_nonneg hr (k+2)
  rw [sum_range_succ',sum_range_succ'] at he
  norm_num at he
  rw [show (∑ j : Fin k, r^(j.val+2) / (j.val+2).factorial) =
      ∑ i ∈ range k, r^(i+2) / (i+2).factorial from
        Fin.sum_univ_eq_sum_range (fun j => r^(j+2) / (j+2).factorial) k]
  unfold expo
  linarith

/-- Weight of s successive truncated degree draws whose sum is d. -/
def renewal (k s d : ℕ) (r : ℝ) :=
  ∑ z : Fin s → Fin k, if (∑ i, ((z i).val+2)) = d then ∏ i, step r (z i) else 0

lemma renewal_nonneg (hr : 0 ≤ r) (k s d : ℕ) : 0 ≤ renewal k s d r :=
  sum_nonneg fun _ _ => ite_nonneg (prod_nonneg fun _ _ => step_nonneg hr _) le_rfl

lemma renewal_succ (k s d : ℕ) (r : ℝ) :
    renewal k (s+1) d r =
      ∑ j : Fin k, if j.val+2 ≤ d then step r j * renewal k s (d-(j.val+2)) r else 0 := by
  unfold renewal
  rw [← (Fin.consEquiv (fun _ : Fin (s+1) => Fin k)).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  by_cases h : j.val+2 ≤ d
  · rw [ite_eq_left h,mul_sum]
    apply sum_congr rfl
    intro z _
    simp only [Fin.consEquiv_apply,Fin.sum_univ_succ, Fin.prod_univ_succ,Fin.cons_zero,
      Fin.cons_succ,mul_ite,mul_zero]
    exact if_congr (by omega) rfl rfl
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro z _
  simp only [Fin.consEquiv_apply,Fin.sum_univ_succ,Fin.cons_zero]
  exact ite_eq_right (by omega)

lemma renewal_sum (hr : 0 ≤ r) (k n d : ℕ) :
    (∑ s ∈ range (n+1), renewal k s d r) ≤ 1 := by
  have h₀ (d' : ℕ) : renewal k 0 d' r = if 0 = d' then 1 else 0 := by
    simp [renewal]
  induction n generalizing d with
  | zero =>
    rw [sum_range_one,h₀]
    split <;> norm_num
  | succ n ih =>
    rw [sum_range_succ',h₀]
    simp_rw [renewal_succ]
    rw [sum_comm]
    by_cases hd : d = 0
    · simp [hd]
    rw [ite_eq_right (Ne.symm hd),add_zero]
    refine (sum_le_sum ?_).trans (step_sum hr k)
    intro j _
    by_cases hj : j.val+2 ≤ d
    · simp only [hj,ite_true,← mul_sum]
      exact mul_le_of_le_one_right (step_nonneg hr _) (ih _)
    simpa only [hj,ite_false,sum_const_zero] using (step_nonneg hr j)

def vector (z : Fin s → Fin k) (i : Fin s) := (z i).val+2

lemma vector_mass (hr : 0 ≤ r) (z : Fin s → Fin k) (hz : (∑ i, vector z i) = d) :
    (expo r)^s * (∏ i, step r (z i)) =
      r^d * ∏ i, (1:ℝ)/(vector z i).factorial := by
  rw [← show (∏ _ : Fin s, expo r) = expo r ^ s by simp,← prod_mul_distrib,
    ← hz, ← prod_pow_eq_pow_sum,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [step_times hr,vector]; ring

lemma volume_of_vector (z : Fin s → Fin k) (hz : (∑ i, vector z i) = 2*m) :
    (∑ v : Word s m, bit (freq v = vector z)) =
      (2*m).factorial * ∏ i, (1:ℝ)/(vector z i).factorial := by
  have hN : Fintype.card (Slot m) = 2*m := by simp [Slot,Fintype.card_prod,mul_comm]
  let e := Fintype.equivFinOfCardEq hN
  calc
    _ = Histogram.classMass (2*m) (fun _ => 1) (vector z) := by
      apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin s)))
      intro v
      have he : Histogram.counts ((Equiv.arrowCongr e (Equiv.refl (Fin s))) v) = freq v :=
        funext fun i => Arms.freq_change e v i
      simp only [he,prod_const_one,bit]
      by_cases h : freq v = vector z <;> simp [h]
    _ = _ := by rw [Histogram.class_formula _ _ _ hz]; simp only [one_pow]

def code (v : Word s m) (i : Fin s) : Fin (2*m+1) :=
  ⟨freq v i - 2, by
    have hh := (single_le_sum (f := freq v) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq
      (sum_freq v)
    omega⟩

lemma code_vector {v : Word s m} (hv : v ∈ words s m) : freq v = vector (code v) :=
  funext fun i => (Nat.sub_add_cancel ((mem_filter.mp hv).2.2 i)).symm

lemma word_bound (hr : 0 ≤ r) (s m : ℕ) :
    ((words s m).card:ℝ) * r^(2*m) ≤
      (2*m).factorial * (expo r)^s * renewal (2*m+1) s (2*m) r := by
  rw [← show (∑ _v ∈ words s m, (1:ℝ) * r^(2*m)) = (words s m).card*r^(2*m) by simp]
  rw [← sum_fiberwise (words s m) code,renewal,mul_sum]
  apply sum_le_sum
  intro z _
  by_cases hz : (∑ i, ((z i).val+2)) = 2*m
  · rw [ite_eq_left hz,mul_assoc,vector_mass hr z hz]
    calc
      _ ≤ ∑ v : Word s m, bit (freq v = vector z) * r^(2*m) := by
        refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun v _ _ => mul_nonneg (bit_nonneg _) (by positivity)))
        intro v hv
        obtain ⟨hv,he⟩ := mem_filter.mp hv
        rw [bit_yes ((code_vector hv).trans (congrArg vector he))]
      _ = _ := by rw [← sum_mul,volume_of_vector z hz]; ring
  have he : ((words s m).filter fun v => code v = z) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    apply hz
    change (∑ i, vector z i) = 2*m
    rw [← he,← code_vector hv,sum_freq]
  rw [ite_eq_right hz,mul_zero,he,sum_empty]

end

end CliqueSubdivisions.Forest
