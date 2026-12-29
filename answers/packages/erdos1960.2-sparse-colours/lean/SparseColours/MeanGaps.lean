module

public import SparseColours.BlockTail

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {I : Type} [Fintype I] [Nonempty I]

def cdf (X : I → ℝ) (m : ℝ) := avg fun i => if X i ≤ m then (1:ℝ) else 0

lemma cdf_bounds (X : I → ℝ) (m : ℝ) : 0 ≤ cdf X m ∧ cdf X m ≤ 1 := by
  constructor
  · exact avg_nonneg fun i => by split <;> simp
  · exact (avg_le (g := fun _ => (1:ℝ)) (fun i => by split <;> simp)).trans_eq (avg_const _)

lemma cdf_left (X : I → ℝ) {m : ℝ} (h : m ≤ avg X) :
    (avg X-m)^2 * cdf X m ≤ variance X := by
  have he := centered X (avg X)
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at he
  rw [← he,cdf,← mul_avg]
  refine avg_le fun i => ?_
  split
  · rename_i hi
    rw [mul_one]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) _
  · rw [mul_zero]
    exact sq_nonneg _

lemma cdf_right (X : I → ℝ) {m : ℝ} (h : avg X ≤ m) :
    (m-avg X)^2 * (1 - cdf X m) ≤ variance X := by
  have he := centered X (avg X)
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at he
  have ht : 1 - cdf X m = avg (fun i => if X i ≤ m then (0:ℝ) else 1) := by
    rw [sub_eq_iff_eq_add',cdf,← avg_add]
    refine (avg_const (A:=I) 1).symm.trans (congrArg avg (funext fun i => ?_))
    split <;> norm_num
  rw [← he,ht,← mul_avg]
  refine avg_le fun i => ?_
  split
  · rw [mul_zero]
    exact sq_nonneg _
  rename_i hi
  rw [mul_one,sub_sq_comm (avg X)]
  exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) _

lemma cdf_small (X : I → ℝ) {m L : ℝ} (hL : 0 < L)
    (hv : variance X ≤ L^2/2) (h : m + L ≤ avg X) : cdf X m ≤ 1/2 := by
  have hk := cdf_left X (m:=m) (by linarith)
  have ht := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hL.le (show L ≤ avg X - m by linarith) 2) (cdf_bounds X m).1).trans hk
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hL)
  linarith only [ht,hv]

lemma cdf_large (X : I → ℝ) {m L η : ℝ} (hL : 0 < L) (hη : 0 < η)
    (hv : variance X ≤ L^2*η) (h : η ≤ 1 - cdf X m) : m ≤ avg X + L := by
  by_contra! hh
  have hk := cdf_right X (m:=m) (by linarith)
  have ht := (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans hk
  exact (mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ (show L < m-avg X by linarith) hL.le (by decide : (2:ℕ) ≠ 0)) hη).not_ge
      (ht.trans hv)

lemma avg_prefix {E : Type} [Fintype E] [Nonempty E] {m L : ℕ} (h : m ≤ L)
    (F : (Fin m → E) → ℝ) :
    avg (fun ω : Fin L → E => F (first h ω)) = avg F := by
  induction L,h using Nat.le_induction with
  | base => rfl
  | succ L h ih =>
    rw [← ih]
    exact iid_init (fun ω => F (first h ω))

variable {n m Γ : ℕ} (q : ℕ) [NeZero q] (r : ℕ)

def iidHit (q : ℕ) [NeZero q] (r : ℕ) {n L : ℕ} (ω : Fin L → Pair (Fin n)) :=
  total (feasible q r) 0 ω

def iidMean (q : ℕ) [NeZero q] (Γ n r : ℕ) :=
  avg (iidHit (L := Γ*n) (n := n) q r)

def iidGood (q : ℕ) [NeZero q] (n r m : ℕ) :=
  draws (feasible q r) m (0 : Graph (Fin n))

lemma iid_good_nn (n m : ℕ) : 0 ≤ iidGood q n r m := draws_nonneg (feasible_nonneg q r) _ _

lemma iid_cdf (hn : 2 ≤ n) (hm : m ≤ Γ*n) :
    1 - cdf (iidHit (n:=n) (L:=Γ*n) q r) m = iidGood q n r m := by
  have := pair_nonempty (V:=Fin n) (by simpa)
  change 1 - cdf (fun i : Fin (Γ*n) → Pair (Fin n) => total (feasible q r) 0 i) m = _
  simp only [cdf,failure_flag q r hm,avg_sub,avg_const,sub_sub_cancel]
  rw [avg_prefix hm (fun ω => feasible q r (lastGraph 0 ω)),last_avg]
  rfl


lemma iid_bounds (Γ n : ℕ) (hn : 2 ≤ n) :
    0 ≤ iidMean q Γ n r ∧ iidMean q Γ n r ≤ (Γ:ℝ)*n+1 := by
  have := pair_nonempty (V:=Fin n) (by simpa)
  refine ⟨avg_nonneg fun ω => by unfold iidHit total; exact sum_nonneg fun _ _ => feasible_nonneg _ _ _,?_⟩
  refine le_trans (avg_le (g:=fun _ => (Γ:ℝ)*n+1) ?_) (avg_const _).le
  intro ω
  have hz : feasible q r (0 : Graph (Fin n)) = 1 := by
    have h := opt_le q (0 : Graph (Fin n)) (fun _ => 0)
    simp [cost] at h
    simp [feasible,h]
  exact (length_le (feasible_anti q r) 0 ω).trans_eq (by rw [hz,Nat.cast_mul,mul_one])

def lossProb (Γ : ℕ) := Real.exp (-(12*Γ:ℝ))/8

lemma loss_pos (Γ : ℕ) : 0 < lossProb Γ := by unfold lossProb; positivity

lemma loss_le (Γ : ℕ) : lossProb Γ ≤ 1/2 := by
  have := Real.exp_le_one_iff.mpr (show -(12*Γ:ℝ) ≤ 0 by simp)
  unfold lossProb
  linarith

structure LocationBound (q : ℕ) [NeZero q] (Γ : ℕ) (K : ℝ) : Prop where
  large : 1 ≤ K
  size : 4*(Γ:ℝ) ≤ K^2
  early : ∀ n r m : ℕ, 2 ≤ n → (m:ℝ) + K*Real.sqrt n ≤ iidMean q Γ n r →
      1/2 ≤ iidGood q n r m
  late : ∀ n r m : ℕ, 2 ≤ n → m ≤ Γ*n → lossProb Γ ≤ iidGood q n r m →
      (m:ℝ) ≤ iidMean q Γ n r + K*Real.sqrt n

lemma sqrtn_one (hn : 1 ≤ n) : 1 ≤ Real.sqrt n := by
  simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast hn)

lemma location_bound (Γ : ℕ) (hq : 3 ≤ q) : ∃ K, LocationBound q Γ K := by
  obtain ⟨C,hC,hv⟩ := capped_variance Γ
  let K := 1 + Real.sqrt (4*Γ) + Real.sqrt (C*Γ/lossProb Γ)
  have hp := loss_pos Γ
  have hK : 1 ≤ K := by
    unfold K
    linarith [Real.sqrt_nonneg (4*Γ), Real.sqrt_nonneg (C*Γ/lossProb Γ)]
  have hV (n r : ℕ) (hn : 2 ≤ n) :
      variance (iidHit (n := n) (L := Γ*n) q r) ≤ (K * Real.sqrt n)^2 * lossProb Γ := by
    have ht := hv (V:=Fin n) (by simpa) q hq r (Γ*n) (by simp)
    have hs : C*Γ ≤ K^2 * lossProb Γ := by
      rw [← div_le_iff₀ hp]
      refine (Real.sqrt_le_iff.mp (show Real.sqrt _ ≤ K from ?_)).2
      unfold K
      linarith [Real.sqrt_nonneg (4*Γ)]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    rw [Nat.cast_mul] at ht
    exact ht.trans (by linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) n)])
  refine ⟨K,hK,?_,?_,?_⟩
  · refine (Real.sqrt_le_iff.mp (show Real.sqrt _ ≤ K from ?_)).2
    unfold K
    linarith [Real.sqrt_nonneg (C*Γ/lossProb Γ)]
  · intro n r m hn h
    have hn' := (iid_bounds q r Γ n hn).2
    have hm : m ≤ Γ*n := by
      have hh : 1 ≤ K*Real.sqrt n := one_le_mul_of_one_le_of_one_le hK (sqrtn_one (by omega))
      exact_mod_cast (show (m:ℝ) ≤ Γ * (n:ℝ) by linarith)
    have := pair_nonempty (V:=Fin n) (by simpa)
    have hK' : 0 < K := by linarith
    rw [← iid_cdf q r hn hm]
    have hs := cdf_small _ (show 0 < K*Real.sqrt n by positivity)
      ((hV n r hn).trans (by
        linarith only [mul_le_mul_of_nonneg_left (loss_le Γ) (sq_nonneg (K*Real.sqrt n))])) h
    linarith only [hs]
  · intro n r m hn hm h
    have := pair_nonempty (V:=Fin n) (by simpa)
    have hK' : 0 < K := by linarith
    rw [← iid_cdf q r hn hm] at h
    exact cdf_large _ (by positivity) hp (hV n r hn) h

end SparseColours.Occ
