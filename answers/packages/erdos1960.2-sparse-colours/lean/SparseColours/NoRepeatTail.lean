module

public import SparseColours.QuantileBounds
public import SparseColours.RestartDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {m : ℕ} (q : ℕ) [NeZero q]

lemma last_snoc {E : Type} (ω : Fin (m+1) → E) :
    lastGraph 0 ω = ω (Fin.last m) ::ₘ lastGraph 0 (Fin.init ω) := by
  have he : List.ofFn ω = List.ofFn (Fin.init ω) ++ [ω (Fin.last m)] := by
    rw [List.ofFn_succ',List.concat_eq_append]
    rfl
  rw [last_list,last_list,he]
  simp

lemma total_snoc {E : Type} (F : Multiset E → ℝ) (x : Multiset E) (ω : Fin (m+1) → E) :
    total F x ω = total F x (Fin.init ω) + F (lastGraph x ω) := by
  induction m generalizing x with
  | zero =>
    rw [total_succ,last_succ]
    simp [total,lastGraph,history]
  | succ m ih =>
    rw [total_succ,total_succ F x (Fin.init ω),last_succ,ih,← add_assoc]
    rfl

lemma last_extend (ω : Fresh V m) (a : Free ω) :
    lastGraph 0 (extend ω a).val = a.val ::ₘ lastGraph 0 ω.val := by
  rw [last_snoc]
  simp [extend]

lemma avg_extend (f : Fresh V (m+1) → ℝ) :
    avg f = avg (fun ω : Fresh V m => avg (fun a : Free ω => f (extend ω a))) := by
  rw [avg,← Equiv.sum_comp (extendEquiv V m) f,Fintype.sum_sigma,fresh_step,Nat.cast_mul]
  change _ * (∑ ω : Fresh V m, ∑ a : Free ω, f (extend ω a)) = _
  simp only [avg,free_count,← mul_sum,mul_inv_rev]
  ring

omit [NeZero q] in
lemma used_count (ω : Fresh V m) (c : V → Fin q) :
    ∑ a ∈ unavailable ω, clash q c a = 2 * (cost q (lastGraph 0 ω.val) c:ℝ) := by
  unfold unavailable
  rw [sum_biUnion]
  · have h (e : Pair V) : clash q c (flipPair e) = clash q c e := by
      simp [clash,flipPair,eq_comm]
    simp only [sum_pair (flip_ne _),h,← two_mul,← mul_sum,last_list,add_zero]
    congr 1
    unfold cost
    change _ = (((List.ofFn ω.val).map (fun a => if c a.val.1 = c a.val.2 then
      (1:ℕ) else 0)).sum : ℝ)
    rw [List.map_ofFn,List.sum_ofFn]
    simp [clash]
  · intro i _ k _ hik
    refine disjoint_left.mpr ?_
    intro e hi hk
    simp only [mem_insert,mem_singleton,← same_key] at hi hk
    exact hik (ω.property (hi.symm.trans hk))

lemma free_nonempty (hm : m < lengthAll V) (ω : Fresh V m) : Nonempty (Free ω) :=
  Fintype.card_pos_iff.mp (by rw [free_count]; omega)


lemma free_clash (hn : 2*q ≤ Fintype.card V) (hm : m < lengthAll V)
    (ω : Fresh V m) (c : V → Fin q) {r : ℕ} (hr : 4*q*r ≤ lengthAll V)
    (hc : cost q (lastGraph 0 ω.val) c ≤ r) :
    (1:ℝ)/(4*q) ≤ avg (fun a : Free ω => clash q c a.val) := by
  have hh : (∑ a : Free ω, clash q c a.val) =
      (∑ a, clash q c a) - 2 * (cost q (lastGraph 0 ω.val) c:ℝ) := by
    rw [← used_count,← sum_sdiff_eq_sub (subset_univ (unavailable ω))]
    exact (sum_subtype _ (by intro a; exact mem_sdiff.trans (and_iff_right (mem_univ _)))
      (clash q c)).symm
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hT : (0:ℝ) < lengthAll V := Nat.cast_pos.mpr (by omega)
  have hf : (0:ℝ) < Fintype.card (Free ω) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (free_nonempty hm ω))
  have ha := clash_avg q hn c
  rw [avg,pair_twice,Nat.cast_mul,Nat.cast_ofNat] at ha
  field_simp at ha
  rw [avg,hh]
  field_simp
  have h₁ : (Fintype.card (Free ω):ℝ) ≤ 2 * lengthAll V := by
    rw [free_count]
    exact_mod_cast Nat.sub_le _ _
  have h₂ : (4:ℝ) * q * (cost q (lastGraph 0 ω.val) c:ℝ) ≤ lengthAll V :=
    by exact_mod_cast (Nat.mul_le_mul_left (4*q) hc).trans hr
  linarith only [h₁,h₂,ha]

def retained (c : V → Fin q) (r : ℕ) (x : Graph V) :=
  if cost q x c ≤ r then discount q c x else 0

omit [NeZero q] in
lemma retained_nn (c : V → Fin q) (r : ℕ) (x : Graph V) : 0 ≤ retained q c r x := by
  unfold retained
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma retained_step (hn : 2*q ≤ Fintype.card V) (hm : m < lengthAll V)
    (ω : Fresh V m) (c : V → Fin q) {r : ℕ} (hr : 4*q*r ≤ lengthAll V) :
    avg (fun a : Free ω => retained q c r (lastGraph 0 (extend ω a).val)) ≤
      Real.exp (-(1:ℝ)/(8*q)) * retained q c r (lastGraph 0 ω.val) := by
  let x := lastGraph 0 ω.val
  have := free_nonempty hm ω
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [Real.add_one_le_exp 1])
  simp only [last_extend]
  by_cases hc : cost q x c ≤ r
  · have h (a : Free ω) : retained q c r (a.val ::ₘ x) ≤
        (1 - (1/2:ℝ) * clash q c a.val) * retained q c r x := by
      rw [retained,retained,ite_eq_left hc]
      refine le_trans (b:=discount q c (a.val ::ₘ x)) ?_ ?_
      · split
        · exact le_rfl
        · exact (Real.exp_pos _).le
      unfold discount clash
      rw [cost_cons]
      split
      · simp only [Nat.cast_add,Nat.cast_one,neg_add,Real.exp_add]
        exact mul_le_mul_of_nonneg_right (by linarith only [he]) (Real.exp_pos _).le
      · simp
    refine (avg_le h).trans ?_
    rw [avg_mul,avg_sub,avg_const,mul_avg]
    apply mul_le_mul_of_nonneg_right _ (retained_nn _ _ _ _)
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [show -(1:ℝ)/(8*q) = -(1/2) * (1/(4*q)) by ring]
    linarith only [free_clash q hn hm ω c hr hc]
  · have hz (a : Free ω) : ¬cost q (a.val ::ₘ x) c ≤ r :=
      fun he => hc ((cost_mono q (Multiset.le_cons_self _ _) c).trans he)
    change avg (fun a : Free ω => retained q c r (a.val ::ₘ x)) ≤ _ * retained q c r x
    simp only [retained,ite_eq_right hc,ite_eq_right (hz _),avg_zero,mul_zero,le_refl]


lemma retained_bound (hn : 2*q ≤ Fintype.card V) (hm : m ≤ lengthAll V)
    (c : V → Fin q) {r : ℕ} (hr : 4*q*r ≤ lengthAll V) :
    avg (fun ω : Fresh V m => retained q c r (lastGraph 0 ω.val)) ≤
      Real.exp (-(m:ℝ)/(8*q)) := by
  induction m with
  | zero =>
    have := Fintype.card_pos_iff.mp (fresh_pos hm)
    simp [retained,discount,cost,lastGraph,history]
  | succ m ih =>
    rw [avg_extend]
    refine (avg_le (fun ω => retained_step q hn hm ω c hr)).trans ?_
    rw [mul_avg]
    refine (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,Nat.cast_succ]
    congr 1
    ring

lemma retained_survival (r : ℕ) (x : Graph V) :
    feasible q r x ≤ Real.exp (r:ℝ) * ∑ c, retained q c r x := by
  by_cases h : opt q x ≤ r
  · obtain ⟨c,hc⟩ := exists_opt q x
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun c => retained q c r x) (fun _ _ => retained_nn _ _ _ _) (mem_univ c))
        (Real.exp_pos _).le)
    rw [retained,ite_eq_left (hc.le.trans h),discount,← Real.exp_add,hc,feasible,ite_eq_left h]
    exact Real.one_le_exp_iff.mpr (by exact sub_nonneg.mpr (by exact_mod_cast h))
  · rw [feasible,ite_eq_right h]
    exact mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => retained_nn _ _ _ _)

def longCap (q R : ℕ) := 16 * q * (q+R+1)

def slope (q : ℕ) : ℝ := 1 / (16 * (q:ℝ))

lemma slope_pos : 0 < slope q := div_pos zero_lt_one
  (mul_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos q)))

lemma union_decay {R r : ℕ} (hr : r ≤ R * Fintype.card V)
    (hm : longCap q R * Fintype.card V ≤ m) :
    Real.exp (r:ℝ) * ((q:ℝ)^(Fintype.card V) * Real.exp (-(m:ℝ)/(8*q))) ≤
      Real.exp (-(slope q) * m) := by
  have h : (q:ℝ)^Fintype.card V ≤ Real.exp (Fintype.card V * (q:ℝ)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have he : (r:ℝ) ≤ R * (Fintype.card V:ℝ) := by exact_mod_cast hr
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hi : 16 * (q:ℝ) * (q+R+1) * Fintype.card V ≤ m := by exact_mod_cast hm
  unfold slope
  field_simp
  linarith only [hi,mul_le_mul_of_nonneg_right he hq.le,
    mul_nonneg hq.le (Nat.cast_nonneg (Fintype.card V))]

lemma full_tail (hn : 2*q ≤ Fintype.card V) {R r : ℕ} (hr : r ≤ R * Fintype.card V)
    (hm : longCap q R * Fintype.card V ≤ m) :
    avg (fun ω : Fin m → Pair V => feasible q r (lastGraph 0 ω)) ≤
      Real.exp (-(slope q) * m) := by
  rw [last_avg]
  refine (draws_le (survival q r) m 0).trans ?_
  rw [draws_mul,draws_sum]
  have h (c : V → Fin q) : draws (discount q c) m 0 ≤ Real.exp (-(m:ℝ)/(8*q)) := by
    refine (discount_bound q hn c m).trans (Real.exp_le_exp.mpr ?_)
    have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun c _ => h c))
    (Real.exp_pos _).le).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact union_decay q hr hm

lemma full_fresh_tail (hn : 2*q ≤ Fintype.card V) {R r : ℕ} (hr : r ≤ R * Fintype.card V)
    (hm : longCap q R * Fintype.card V ≤ m) (hT : m ≤ lengthAll V) :
    avg (fun ω : Fresh V m => feasible q r (lastGraph 0 ω.val)) ≤
      Real.exp (-(slope q) * m) := by
  have h₀ : 4*q*r ≤ lengthAll V := by
    refine le_trans (Nat.mul_le_mul_left (4*q) hr) (le_trans ?_ (hm.trans hT))
    rw [← mul_assoc,longCap]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  refine (avg_le (fun ω : Fresh V m => retained_survival q r (lastGraph 0 ω.val))).trans ?_
  rw [mul_avg,avg_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ)
    (fun c _ => retained_bound q hn hT c h₀)) (Real.exp_pos _).le).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact union_decay q hr hm

end SparseColours.Occ
