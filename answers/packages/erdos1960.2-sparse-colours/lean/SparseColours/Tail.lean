module

public import SparseColours.Birthday

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {L m : ℕ} (q : ℕ) [NeZero q]

def clash (c : V → Fin q) (e : Pair V) : ℝ :=
  if c e.val.1 = c e.val.2 then 1 else 0

lemma clash_sum (c : V → Fin q) :
    (Fintype.card V:ℝ)^2 ≤ q * ((∑ e, clash q c e) + (Fintype.card V:ℝ)) := by
  let s (i : Fin q) := univ.filter (fun v => c v = i)
  let m (i : Fin q) := ((s i).card:ℝ)
  have hm : ∑ i, m i = (Fintype.card V:ℝ) := by
    unfold m s
    exact_mod_cast (show ∑ i, (univ.filter fun v => c v = i).card = Fintype.card V
      by rw [sum_card_fiberwise_eq_card_filter]; simp)
  have h (e : Pair V) : clash q c e =
      ∑ i, if e.val.1 ∈ s i ∧ e.val.2 ∈ s i then (1:ℝ) else 0 := by
    simp [s,clash,ite_and,eq_comm]
  have he : (∑ e, clash q c e) + (Fintype.card V:ℝ) = ∑ i, (m i)^2 := by
    simp only [h]
    rw [sum_comm,← hm,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [pair_flag]
    unfold m
    ring
  rw [he]
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hj := jensen_sq m
  simp only [avg,Fintype.card_fin,hm] at hj
  field_simp at hj
  exact hj

lemma clash_avg (hn : 2*q ≤ Fintype.card V) (c : V → Fin q) :
    (1:ℝ) / (2*q) ≤ avg (clash q c) := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hn' : (2:ℝ)*q ≤ Fintype.card V := by exact_mod_cast hn
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hp : 0 < (Fintype.card V:ℝ) := by linarith
  have hd : 0 < (Fintype.card V:ℝ)-1 := by linarith
  rw [avg,pair_normalise]
  field_simp
  linarith only [clash_sum q c,mul_le_mul_of_nonneg_right hn' hp.le,hp]

def discount (c : V → Fin q) (x : Graph V) := Real.exp (-(cost q x c : ℝ))

lemma discount_step (hn : 2*q ≤ Fintype.card V) (c : V → Fin q) (x : Graph V) :
    avg (fun e => discount q c (e ::ₘ x)) ≤
      Real.exp (-(1:ℝ)/(4*q)) * discount q c x := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have := pair_nonempty (V:=V) (by have := NeZero.ne q; omega)
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [Real.add_one_le_exp 1])
  have hh (e : Pair V) :
      discount q c (e ::ₘ x) ≤ (1 - (1/2:ℝ) * clash q c e) * discount q c x := by
    unfold discount clash
    rw [cost_cons]
    split
    · simp only [Nat.cast_add,Nat.cast_one,neg_add,Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith only [he]) (Real.exp_pos _).le
    · simp
  refine (avg_le hh).trans ?_
  rw [avg_mul,avg_sub,avg_const,mul_avg]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine le_trans ?_ (Real.add_one_le_exp _)
  have hc := clash_avg q hn c
  rw [show -(1:ℝ)/(4*q) = -(1/2) * (1/(2*q)) by ring]
  linarith only [hc]


lemma discount_bound (hn : 2*q ≤ Fintype.card V) (c : V → Fin q) (L : ℕ) :
    draws (discount q c) L 0 ≤ Real.exp (-(L:ℝ)/(4*q)) := by
  induction L with
  | zero => simp [discount,draws,cost]
  | succ L ih =>
    rw [draws_succ]
    refine (draws_le (discount_step q hn c) L 0).trans ?_
    rw [draws_mul]
    refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,Nat.cast_succ]
    congr 1
    ring

lemma survival (r : ℕ) (x : Graph V) :
    feasible q r x ≤ Real.exp (r:ℝ) * ∑ c, discount q c x := by
  obtain ⟨c,hc⟩ := exists_opt q x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun c => discount q c x) (fun _ _ => (Real.exp_pos _).le)
      (mem_univ c)) (Real.exp_pos _).le)
  rw [discount,← Real.exp_add,hc,feasible]
  split
  · rename_i h
    exact Real.one_le_exp_iff.mpr (by exact sub_nonneg.mpr (by exact_mod_cast h))
  · exact (Real.exp_pos _).le

def horizon (q R : ℕ) := 4 * q * (q+R+1)

lemma improbable (hn : 2*q ≤ Fintype.card V) {R r : ℕ} (hr : r ≤ R * Fintype.card V) :
    draws (feasible q r) (horizon q R * Fintype.card V) (0 : Graph V) ≤
      Real.exp (-(Fintype.card V:ℝ)) := by
  let L := horizon q R * Fintype.card V
  refine (draws_le (survival q r) L 0).trans ?_
  rw [draws_mul,draws_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun c _ => discount_bound q hn c L))
    (Real.exp_pos _).le).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have h : (q:ℝ)^Fintype.card V ≤ Real.exp (Fintype.card V * (q:ℝ)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have he : (r:ℝ) ≤ R * (Fintype.card V:ℝ) := by exact_mod_cast hr
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  unfold L horizon
  push_cast
  field_simp
  linarith only [he]

end SparseColours.Occ
