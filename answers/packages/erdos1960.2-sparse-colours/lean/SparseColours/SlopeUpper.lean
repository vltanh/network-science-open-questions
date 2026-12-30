module

public import SparseColours.SlopeLimit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ.Slope

open Filter Topology
open Real (sqrt exp)

variable {n m q : ℕ} [NeZero q] {t z d : ℝ}

def clashLower (q n : ℕ) : ℝ := ((n:ℝ)/q-1)/(n-1)

lemma clash_sharp (hn : 2 ≤ n) (c : Fin n → Fin q) :
    clashLower q n ≤ avg (clash q c) := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ)-1 := by linarith
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hv := clash_sum q c
  rw [Fintype.card_fin] at hv
  rw [clashLower,avg,pair_normalise,Fintype.card_fin]
  field_simp
  linarith only [hv]

def penalty (z : ℝ) (c : Fin n → Fin q) (g : Graph (Fin n)) : ℝ :=
  exp (-z * cost q g c)

lemma penalty_step (hn : 2 ≤ n) (hz : 0 < z) (c : Fin n → Fin q) (g : Graph (Fin n)) :
    avg (fun e => penalty z c (e ::ₘ g)) ≤
      exp (-(1-exp (-z)) * clashLower q n) * penalty z c g := by
  have := inside_nonempty hn
  have hh (e : Pair (Fin n)) : penalty z c (e ::ₘ g) =
      (1 - (1-exp (-z)) * clash q c e) * penalty z c g := by
    unfold penalty clash
    rw [cost_cons]
    split
    · simp [mul_add,Real.exp_add]
    · simp
  simp only [hh,avg_mul,avg_sub,avg_const,mul_avg]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine le_trans ?_ (Real.add_one_le_exp _)
  have h := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz.le))
  linarith only [mul_le_mul_of_nonneg_left (clash_sharp hn c) h]

lemma penalty_bound (hn : 2 ≤ n) (hz : 0 < z) (c : Fin n → Fin q) (m : ℕ) :
    draws (penalty z c) m 0 ≤ exp (-(m:ℝ)*(1-exp (-z)) * clashLower q n) := by
  induction m with
  | zero => simp [penalty,draws,cost]
  | succ m ih =>
    rw [draws_succ]
    refine (draws_le (penalty_step hn hz c) m 0).trans ?_
    rw [draws_mul]
    refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,Nat.cast_succ]
    congr 1
    ring

lemma union_colours (q : ℕ) [NeZero q] (hz : 0 < z) (r : ℕ) (g : Graph (Fin n)) :
    feasible q r g ≤ exp (z*r) * ∑ c : Fin n → Fin q, penalty z c g := by
  obtain ⟨c,hc⟩ := exists_opt q g
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun c => penalty z c g) (fun _ _ => (Real.exp_pos _).le)
      (mem_univ c)) (Real.exp_pos _).le)
  rw [penalty,← Real.exp_add,hc,feasible]
  split
  · rename_i h
    rw [Real.one_le_exp_iff,neg_mul,← sub_eq_add_neg]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hz.le)
  · exact (Real.exp_pos _).le

lemma first_moment (q : ℕ) [NeZero q] (hn : 2 ≤ n) (hz : 0 < z) (r m : ℕ) :
    iidGood q n r m ≤ exp (n * Real.log q + z*r - m*(1-exp (-z)) * clashLower q n) := by
  refine (draws_le (union_colours q hz r) m 0).trans ?_
  rw [draws_mul,draws_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun c _ => penalty_bound hn hz c m))
    (Real.exp_pos _).le).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,Nat.cast_pow]
  have he : (q:ℝ)^n = exp (n * Real.log q) := by
    rw [Real.exp_natCast_mul,Real.exp_log (Nat.cast_pos.mpr (NeZero.pos q))]
  rw [he,← Real.exp_add,← Real.exp_add]
  congr 1
  ring


omit [NeZero q] in
lemma clash_limit (q : ℕ) :
    Tendsto (clashLower q) atTop (𝓝 (1/(q:ℝ))) := by
  have hz := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have hh := (hz.const_sub (1/(q:ℝ))).div (hz.const_sub 1) (by norm_num)
  rw [sub_zero,sub_zero,div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ)-1 := by linarith
  simp only [Pi.div_apply,clashLower]
  conv_lhs => rhs; lhs; rw [← div_self (show (n:ℝ) ≠ 0 by positivity)]
  field_simp

lemma exponent_limit (hq : 3 ≤ q) (ht : 0 ≤ t) (hz : 0 < z)
    (hd : 0 ≤ d) (hd' : d < threshold q t) :
    (1-exp (-z)) * d ≤ (q:ℝ) * (Real.log q + z*t) := by
  have hg := (iid_budget hq ht hd).1 hd'
  have hh := hg.eventually_const_lt (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))
  have hs := (tendsto_const_nhds (x:=Real.log q)).add ((budget_limit ht).const_mul z)
  have hv := ((budget_limit hd).mul_const (1-exp (-z))).mul (clash_limit q)
  have h : 0 ≤ Real.log q + z*t - d*(1-exp (-z))*(1/q) := by
    refine le_of_tendsto_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (-1:ℝ))
      (hs.sub hv) ?_
    filter_upwards [hh,eventually_ge_atTop 2] with n hi hn
    have he := Real.exp_le_exp.mp (hi.le.trans
      (first_moment q hn hz (budget t n) (budget d n)))
    field_simp
    linarith only [he]
  have hq' : 0 < (q:ℝ) := by positivity
  field_simp at h
  linarith only [h]

lemma upper (hq : 3 ≤ q) (ht : 0 ≤ t) (hz : 0 < z) :
    (1-exp (-z)) * threshold q t ≤ (q:ℝ) * (Real.log q + z*t) := by
  have hp : 0 < threshold q t := by linarith only [(threshold_location q hq ht).1]
  have hd : Tendsto (fun d : ℝ => d) (𝓝[<] (threshold q t)) (𝓝 (threshold q t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine le_of_tendsto (hd.const_mul (1-exp (-z))) ?_
  have hl : ∀ᶠ d : ℝ in 𝓝[<] (threshold q t), d < threshold q t := self_mem_nhdsWithin
  filter_upwards [hl,hd.eventually_const_lt hp] with d hd hd'
  exact exponent_limit hq ht hz hd'.le hd



omit [NeZero q] in
lemma exp_drop (hz : 0 < z) :
    1/(1+z) ≤ 1-exp (-(1/z)) := by
  rw [Real.exp_neg,le_sub_comm,← one_div]
  refine le_trans (one_div_le_one_div_of_le (show 0 < 1/z+1 by positivity)
    (Real.add_one_le_exp _)) ?_
  field_simp
  linarith

lemma normalized_upper (hq : 3 ≤ q) (hd : 0 < d) :
    threshold q (d^2) / d^2 ≤ (q:ℝ)*(1+1/d)*(1+Real.log q/d) := by
  have h := upper hq (sq_nonneg d) (show 0 < 1/d by positivity)
  have hp : 0 ≤ threshold q (d^2) := by
    linarith only [(threshold_location q hq (sq_nonneg d)).1]
  have hh := (mul_le_mul_of_nonneg_right (exp_drop hd) hp).trans h
  field_simp at hh ⊢
  linarith only [hh]

lemma optimal (hq : 3 ≤ q) :
    Tendsto (fun t : ℝ => threshold q t / t) atTop (𝓝 (q:ℝ)) := by
  have hx := Real.tendsto_sqrt_atTop
  have hv (a : ℝ) := ((tendsto_const_nhds (x:=a)).div_atTop hx).const_add 1
  have hu := ((hv 1).const_mul (q:ℝ)).mul (hv (Real.log q))
  rw [add_zero,mul_one,mul_one] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [le_div_iff₀ ht]
    linarith only [chord_strict hq le_rfl ht, (threshold_location q hq (s:=0) le_rfl).1]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simpa only [Real.sq_sqrt ht.le] using normalized_upper hq (Real.sqrt_pos.mpr ht)


end SparseColours.Occ.Slope
