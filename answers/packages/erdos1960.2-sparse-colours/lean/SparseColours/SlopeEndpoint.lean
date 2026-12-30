module

public import SparseColours.Article
public import SparseColours.SlopeDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ.Slope

open Filter Topology
open Real (sqrt exp)

variable {n m q i : ℕ} {p D : ℝ}

/-- The chance to reach degree q after m further independent trials,
starting from degree i. -/
def reachDegree (q : ℕ) (p : ℝ) : ℕ → ℕ → ℝ
  | 0, i => if q ≤ i then 1 else 0
  | m+1, i => (1-p) * reachDegree q p m i + p * reachDegree q p m (i+1)

lemma reach_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (m i : ℕ) :
    0 ≤ reachDegree q p m i := by
  induction m generalizing i with
  | zero => unfold reachDegree; split <;> norm_num
  | succ m ih =>
    rw [reachDegree]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (ih i)) (mul_nonneg hp (ih _))

lemma reach_mono (hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ) :
    Monotone (reachDegree q p m) := by
  induction m with
  | zero =>
    intro i j hij
    simp only [reachDegree]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  | succ m ih =>
    intro i j hij
    rw [reachDegree, reachDegree]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hij) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih (Nat.succ_le_succ hij)) hp)

lemma reach_more (hp : 0 ≤ p) (hp' : p ≤ 1) (i : ℕ) :
    Monotone (fun m => reachDegree q p m i) := by
  apply monotone_nat_of_le_succ
  intro m
  have h := reach_mono (q:=q) hp hp' m (Nat.le_succ i)
  simp only [reachDegree]
  linarith only [mul_le_mul_of_nonneg_left h hp]

def partialBin (p : ℝ) (m k : ℕ) : ℝ :=
  ∑ i ∈ range k, (m.choose i:ℝ) * p^i

lemma bin_step (p : ℝ) (m k : ℕ) :
    partialBin p (m+1) (k+1) = partialBin p m (k+1) + p * partialBin p m k := by
  unfold partialBin
  rw [sum_range_succ', sum_range_succ' _ k, mul_sum, add_right_comm, ← sum_add_distrib]
  simp only [Nat.choose_zero_right]
  refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
  rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
  ring

lemma bin_zero (p : ℝ) (k : ℕ) : partialBin p 0 (k+1) = 1 := by
  rw [partialBin, sum_range_succ']
  simp

lemma reach_short (q m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (i : ℕ) :
    (1-p)^m * partialBin p m (q-i) ≤ 1 - reachDegree q p m i := by
  induction m generalizing i with
  | zero =>
    by_cases h : q ≤ i
    · simp [reachDegree,h,Nat.sub_eq_zero_of_le h,partialBin]
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q-i ≠ 0)
      simp [reachDegree,h,hk,bin_zero]
  | succ m ih =>
    have h := add_le_add (mul_le_mul_of_nonneg_left (ih i) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih (i+1)) hp)
    rw [reachDegree, pow_succ]
    refine le_trans ?_ (h.trans_eq (by ring))
    by_cases hi : q ≤ i
    · simp [Nat.sub_eq_zero_of_le hi,Nat.sub_eq_zero_of_le (show q ≤ i+1 by omega),partialBin]
    · rw [show q-i = q-(i+1)+1 by omega, bin_step]
      have hh : 0 ≤ partialBin p m (q-(i+1)) :=
        sum_nonneg fun _ _ => by positivity
      linarith only [mul_nonneg (mul_nonneg (sq_nonneg p)
        (pow_nonneg (sub_nonneg.mpr hp') m)) hh]

lemma trial_pos (hn : 2 ≤ n) : 0 < 1/(n:ℝ) ∧ 1/(n:ℝ) ≤ 1 := by
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)⟩

lemma trial_exp (hn : 2 ≤ n) (m : ℕ) :
    exp (-(m:ℝ) / (n-1:ℝ)) ≤ (1-1/(n:ℝ))^m := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : 0 < (n:ℝ)-1 := by linarith
  rw [show -(m:ℝ)/(n-1) = m*(-(1/(n-1:ℝ))) by ring, Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (sub_nonneg.mpr (trial_pos hn).2))
  field_simp
  linarith

def truncatedExp (k : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range k, x^j / j.factorial

lemma series_lower (hn : 2 ≤ n) (hm : q ≤ m) :
    truncatedExp (q-1) (((m:ℝ)-q)/n) ≤ partialBin (1/n) m (q-1) := by
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have h : (m-q)^j ≤ j.factorial * m.choose j := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (show m-q ≤ m+1-j by omega) j).trans (Nat.pow_sub_le_descFactorial _ _)
  have hh : ((m:ℝ)-q)^j ≤ j.factorial * (m.choose j:ℝ) := by
    rw [← Nat.cast_sub hm]
    exact_mod_cast h
  rw [div_pow, div_pow, one_pow]
  field_simp
  linarith

/-- A finite upper bound for the chance that a marked endpoint cannot be peeled. -/
def endpointBound (q n m : ℕ) : ℝ :=
  1 - exp (-(m:ℝ) / (n-1:ℝ)) * truncatedExp (q-1) (((m:ℝ)-q)/n)

lemma reach_bound (hn : 2 ≤ n) (hm : q ≤ m) :
    reachDegree q (1/n) m 1 ≤ endpointBound q n m := by
  have h := trial_pos hn
  have hh : 0 ≤ truncatedExp (q-1) (((m:ℝ)-q)/n) := by
    have hmq : 0 ≤ (m:ℝ)-q := sub_nonneg.mpr (by exact_mod_cast hm)
    exact sum_nonneg fun _ _ => by positivity
  unfold endpointBound
  rw [le_sub_comm]
  exact (mul_le_mul (trial_exp hn m) (series_lower hn hm) hh
    (pow_nonneg (sub_nonneg.mpr h.2) _)).trans (reach_short _ _ h.1.le h.2 _)


lemma truncated_cont (k : ℕ) : Continuous (truncatedExp k) := by
  unfold truncatedExp
  exact continuous_finsetSum _ fun j _ =>
    (continuous_id.pow j).div_const (j.factorial:ℝ)

lemma endpoint_cont (q : ℕ) : Continuous (endpointTail q) := by
  change Continuous (fun d : ℝ => 1 - exp (-(2*d)) * truncatedExp (q-1) (2*d))
  exact continuous_const.sub
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      ((truncated_cont _).comp (continuous_const.mul continuous_id)))

lemma endpoint_range (hq : 3 ≤ q) (hD : 0 ≤ D) :
    0 ≤ endpointTail q D ∧ endpointTail q D < 1 := by
  have h : 0 ≤ 2*D := by positivity
  have hi : 0 ∈ range (q-1) := mem_range.mpr (by omega)
  have ht := single_le_sum (f := fun j => (2*D)^j / (j.factorial:ℝ))
    (fun _ _ => by positivity) hi
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at ht
  unfold endpointTail
  constructor
  · rw [sub_nonneg,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    exact Real.sum_le_exp_of_nonneg h _
  · exact sub_lt_self _ (mul_pos (Real.exp_pos _) (zero_lt_one.trans_le ht))

lemma endpoint_limit (q : ℕ) (hD : 0 ≤ D) :
    Tendsto (fun n => endpointBound q n (budget (2*D) n)) atTop (𝓝 (endpointTail q D)) := by
  have hm := budget_limit (show 0 ≤ 2*D by positivity)
  have he : Tendsto (fun n : ℕ => -(budget (2*D) n:ℝ)/(n-1:ℝ)) atTop (𝓝 (-(2*D))) := by
    have hh := hm.neg.div ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_sub 1)
      (by norm_num)
    rw [sub_zero,div_one] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have hn' : 0 < (n:ℝ)-1 := by linarith
    simp only [Pi.div_apply]
    rw [← div_self (show (n:ℝ) ≠ 0 by positivity)]
    field_simp
  have hs : Tendsto (fun n : ℕ => ((budget (2*D) n:ℝ)-q)/n) atTop (𝓝 (2*D)) := by
    simpa only [sub_zero, sub_div] using hm.sub (tendsto_const_div_atTop_nhds_zero_nat (q:ℝ))
  exact (he.rexp.mul (((truncated_cont (q-1)).tendsto _).comp hs)).const_sub 1

lemma endpoint_estimate (hn : 2 ≤ n) {m M : ℕ} (hm : m ≤ M) (hM : q ≤ M) :
    (reachDegree q (1/n) m 1)^2 ≤ (endpointBound q n M)^2 := by
  have h := trial_pos hn
  exact pow_le_pow_left₀ (reach_nonneg h.1.le h.2 _ _)
    ((reach_more h.1.le h.2 _ hm).trans (reach_bound hn hM)) 2


end SparseColours.Occ.Slope
