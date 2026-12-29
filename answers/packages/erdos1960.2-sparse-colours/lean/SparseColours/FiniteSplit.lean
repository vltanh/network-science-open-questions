module

public import SparseColours.MeanGaps

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {a b n m Γ q : ℕ} [NeZero q] {s K T u v : ℝ}
open Real (sqrt exp)

def share (a n : ℕ) : ℝ := (a:ℝ)/n

def lossFactor (n : ℕ) := 1-6/(n:ℝ)

lemma lossFactor_nn (hn : 12 ≤ n) : 0 ≤ lossFactor n := by
  have hp : 0 < (n:ℝ) := by positivity
  unfold lossFactor
  rw [sub_nonneg,div_le_iff₀ hp,one_mul]
  exact_mod_cast (by omega : 6 ≤ n)

lemma lossFactor_power (hn : 12 ≤ n) (hm : m ≤ Γ*n) :
    exp (-(12*Γ:ℝ)) ≤ lossFactor n^m := by
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have he : 1 ≤ exp (12/(n:ℝ)) * lossFactor n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (lossFactor_nn hn))
    unfold lossFactor
    field_simp
    linarith only [hn']
  have h := pow_le_pow_left₀ zero_le_one he m
  rw [one_pow,mul_pow,← Real.exp_natCast_mul] at h
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm]
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (pow_nonneg (lossFactor_nn hn) _))
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [(by exact_mod_cast hm : (m:ℝ) ≤ Γ * (n:ℝ))]

def finSplit (h : a+b=n) : Fin a ⊕ Fin b ≃ Fin n :=
  Fintype.equivOfCardEq (by simp [h])

lemma loss_share (hn : 12 ≤ n) (ha : n ≤ 6*a) :
    (n:ℝ)*lossFactor n*share a n ≤ a-1 := by
  have hp : 0 < (n:ℝ) := by positivity
  unfold lossFactor share
  field_simp
  have ht : (n:ℝ) ≤ 6 * (a:ℝ) := by exact_mod_cast ha
  linear_combination ht

def evenSplit (h : a+b=n) (hn : 12 ≤ n) (ha : n ≤ 6*a) (hb : n ≤ 6*b) :
    SplitLaw (Fin a) (Fin b) (Fin n) (lossFactor n) (share a n) (share b n) where
  e := finSplit h
  ha := by simp; omega
  hb := by simp; omega
  hT := lossFactor_nn hn
  hu := by unfold share; positivity
  hv := by unfold share; positivity
  hu' := by simp only [Fintype.card_fin]; exact loss_share hn ha
  hv' := by simp only [Fintype.card_fin]; exact loss_share hn hb

def oneSplit (h : a+1=n) (hn : 12 ≤ n) :
    SplitLaw (Fin a) (Fin 1) (Fin n) (lossFactor n) 1 0 where
  e := finSplit h
  ha := by simp; omega
  hb := by simp
  hT := lossFactor_nn hn
  hu := zero_le_one
  hv := le_rfl
  hu' := by
    have hp : 0 < (n:ℝ) := by positivity
    rw [Fintype.card_fin,Fintype.card_fin,mul_one,lossFactor,mul_sub,mul_one,
      mul_div_cancel₀ _ hp.ne']
    linarith only [(show (a:ℝ) + 1 = n by exact_mod_cast h)]
  hv' := by simp

def budget (s : ℝ) (n : ℕ) := ⌊s*n⌋₊

lemma budget_add (s : ℝ) (hs : 0 ≤ s) (h : a+b=n) :
    budget s a + budget s b ≤ budget s n := by
  subst n
  unfold budget
  rw [Nat.cast_add,mul_add]
  apply Nat.le_floor
  rw [Nat.cast_add]
  exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))

lemma blocks_prob (q : ℕ) [NeZero q] {r w j : ℕ} (hr : r+w ≤ j)
    (p : SplitLaw (Fin a) (Fin b) (Fin n) T u v) (m : ℕ) :
    T^m * blocks u v (fun i l => iidGood q a r i * iidGood q b w l) m ≤ iidGood q n j m := by
  simpa only [iidGood,merge,Multiset.map_zero,zero_add] using interpolate q p m hr 0 0


lemma split_bound (hq : LocationBound q Γ K) (hs : 0 ≤ s)
    (h : a+b=n) (hn : 12 ≤ n) (ha : n ≤ 6*a) (hb : n ≤ 6*b)
    (hm : m ≤ Γ*n)
    (hl : (m:ℝ)*share a n + 2*K*sqrt n ≤ iidMean q Γ a (budget s a))
    (hr : (m:ℝ)*share b n + 2*K*sqrt n ≤ iidMean q Γ b (budget s b)) :
    (m:ℝ) ≤ iidMean q Γ n (budget s n) + K*sqrt n := by
  let p := evenSplit h hn ha hb
  have hk := hq.large
  have hk' : 0 < K := by linarith
  have hs' : share a n + share b n = 1 := by
    have hp : (n:ℝ) ≠ 0 := by positivity
    rw [share,share,← add_div,← Nat.cast_add,h,div_self hp]
  have hsz : 4*(m:ℝ) ≤ (K*sqrt n)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have ht : (m:ℝ) ≤ (Γ:ℝ)*n := by exact_mod_cast hm
    linarith only [ht,mul_le_mul_of_nonneg_right hq.size (Nat.cast_nonneg (α:=ℝ) n)]
  refine hq.late n _ m (by omega) hm (le_trans ?_ (blocks_prob q (budget_add s hs h) p m))
  rw [lossProb,div_eq_mul_one_div]
  refine mul_le_mul (lossFactor_power hn hm) ?_ (by norm_num)
    (pow_nonneg p.hT _)
  refine blocks_good p.hu p.hv hs' (by positivity) hsz _ _ (iid_good_nn _ _ _) (iid_good_nn _ _ _) ?_ ?_
  · intro i hi
    apply hq.early a _ i (by omega)
    have hh := Real.sqrt_le_sqrt (show (a:ℝ) ≤ n by exact_mod_cast (by omega : a ≤ n))
    linarith only [hl,hi,mul_le_mul_of_nonneg_left hh hk'.le]
  · intro j hj
    apply hq.early b _ j (by omega)
    have hh := Real.sqrt_le_sqrt (show (b:ℝ) ≤ n by exact_mod_cast (by omega : b ≤ n))
    linarith only [hr,hj,mul_le_mul_of_nonneg_left hh hk'.le]

lemma adjacent_bound (hq : LocationBound q Γ K) (hs : 0 ≤ s)
    (h : a+1=n) (hn : 12 ≤ n) (hm : m ≤ Γ*n)
    (hl : (m:ℝ) + K*sqrt n ≤ iidMean q Γ a (budget s a)) :
    (m:ℝ) ≤ iidMean q Γ n (budget s n) + K*sqrt n := by
  let p := oneSplit h hn
  refine hq.late n _ m (by omega) hm (le_trans ?_ (blocks_prob q (budget_add s hs h) p m))
  have he : iidGood q 1 (budget s 1) 0 = 1 := by
    have h₀ := opt_le q (0 : Graph (Fin 1)) (fun _ => 0)
    simp [cost] at h₀
    simp [iidGood,draws,feasible,h₀]
  rw [blocks_left,he,mul_one,lossProb,div_eq_mul_one_div]
  refine mul_le_mul (lossFactor_power hn hm) (le_trans (by norm_num : (1:ℝ)/8 ≤ 1/2)
    (hq.early a _ m (by omega) ?_)) (by norm_num) (pow_nonneg p.hT _)
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : a ≤ n)))
    (zero_le_one.trans hq.large))) hl

end SparseColours.Occ
