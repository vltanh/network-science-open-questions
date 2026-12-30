module

public import MayerRatios.Moments
public import MayerRatios.Rare

@[expose] public section

namespace MayerRatios.Tree

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ} {f : Space d → ℝ}

def divisor (t : Tree ι) (b : ℝ) := max b (#t.leaves : ℝ)

lemma divisor_pos (t : Tree ι) {b : ℝ} (hb : 0 < b) : 0 < t.divisor b :=
  lt_of_lt_of_le hb (le_max_left ..)

lemma first_sum (hf : Repulsive f) {b : ℝ} (hb : 0 < b)
    (h : (Fintype.card (Option ι) : ℝ) *
      (∑ t : Tree (Option ι), if (#t.leaves:ℝ) < b then t.integralWeight f else 0) ≤
        ∑ t : Tree (Option ι), t.integralWeight f) :
    let n := Fintype.card ι
    (1-1/(n+1:ℝ)) * (n.factorial * rooted f (n+1)) ≤
      ∑ t : Tree ι, ∑ p, (t.attach p).integralWeight f / t.divisor b := by
  intro n
  let m : ℝ := Fintype.card (Option ι)
  have hm : m = (n+1:ℝ) := by simp [m,n]
  have mp : 0 < m := by rw [hm]; positivity
  let g := fun l : ℕ => (max b (l:ℝ))⁻¹
  have sc := single_count hf ι g
  have s (t : Tree (Option ι)) :
      t.integralWeight f - (if (#t.leaves:ℝ) < b then t.integralWeight f else 0) ≤
      t.integralWeight f * g #t.leaves * #t.leaves := by
    split
    · rw [sub_self]
      exact mul_nonneg (mul_nonneg (t.integral_range hf).1 (inv_nonneg.mpr
        (t.divisor_pos hb).le)) (Nat.cast_nonneg _)
    · next ht =>
      have he := le_of_not_gt ht
      have hp : 0 < (#t.leaves:ℝ) := hb.trans_le he
      rw [sub_zero,mul_assoc]
      simp [g,max_eq_right he,hp.ne']
  have a := sum_le_sum (s := univ) fun t _ => s t
  rw [sum_sub_distrib,sc] at a
  have ss : (∑ t : Tree (Option ι), t.integralWeight f) =
      m * (n.factorial * rooted f (n+1)) := by
    rw [sum_integral hf,Fintype.card_option,hm,Nat.factorial_succ]
    push_cast
    unfold n
    ring
  rw [ss] at h a
  have low := le_of_mul_le_mul_left h mp
  have bnd : (1-1/(n+1:ℝ)) * (n.factorial * rooted f (n+1)) ≤
      ∑ t : Tree ι, ∑ p, (t.attach p).integralWeight f * g #(t.attach p).leaves := by
    apply le_of_mul_le_mul_left _ mp
    apply le_trans _ a
    rw [← hm,mul_left_comm,sub_mul,one_mul,← mul_assoc (1/m),one_div,inv_mul_cancel₀ mp.ne',one_mul]
    exact sub_le_sub_left low _
  refine bnd.trans (sum_le_sum fun t _ => sum_le_sum fun p _ => ?_)
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ ((t.attach p).integral_range hf).1
  exact inv_anti₀ (t.divisor_pos hb) (max_le_max le_rfl
    (Nat.cast_le.mpr (t.leaf_change p).1))


lemma second_sum (ι : Type) [Fintype ι] (hf : Repulsive f) {b : ℝ} (hb : 0 < b) :
    let n := Fintype.card ι
    (∑ t : Tree ι, ∑ p, ∑ q, (t.twice p q).integralWeight f / (t.divisor b)^2) ≤
      (1+2/b)^2 * (n.factorial * rooted f (n+2)) := by
  intro n
  have upper := double_count (ι := ι) hf b
  have upper' :
      ∑ t : Tree ι, ∑ p, ∑ q, (t.twice p q).integralWeight f / ((t.twice p q).divisor b)^2 ≤
        n.factorial * rooted f (n+2) := by
    dsimp only at upper
    rw [sum_integral hf,Fintype.card_option,Fintype.card_option,Nat.factorial_succ,
      Nat.factorial_succ] at upper
    push_cast at upper
    rw [add_sub_cancel_right] at upper
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n+1+1)*(n+1) by positivity)
    refine upper.trans_eq ?_
    unfold n
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left upper' (sq_nonneg (1+2/b)))
  simp only [mul_sum]
  refine sum_le_sum fun t _ => sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
  let u := t.twice p q
  have ht : b ≤ t.divisor b := le_max_left ..
  have h : u.divisor b ≤ (1+2/b)*t.divisor b := by
    have hd : (u.leaves.card:ℝ) ≤ t.leaves.card + 2 := by exact_mod_cast t.twice_change p q
    have hh : (2:ℝ) ≤ 2/b*t.divisor b := by
      simpa only [div_mul_cancel₀ _ hb.ne'] using mul_le_mul_of_nonneg_left ht
        (show (0:ℝ) ≤ 2 / b by positivity)
    have hm : (t.leaves.card:ℝ) ≤ t.divisor b := le_max_right ..
    rw [add_mul,one_mul]
    exact max_le (by linarith only [hh,ht]) (by linarith only [hd,hm,hh])
  have hh := pow_le_pow_left₀ (u.divisor_pos hb).le h 2
  rw [mul_pow] at hh
  rw [← mul_div_assoc,div_le_div_iff₀ (pow_pos (t.divisor_pos hb) 2) (pow_pos (u.divisor_pos hb) 2)]
  exact (mul_le_mul_of_nonneg_left hh (u.integral_range hf).1).trans_eq (by unfold u; ring)

lemma squares_div (t : Tree ι) (hf : Repulsive f) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    let m : ℝ := Fintype.card (Option ι)
    2*r * (∑ p, (t.attach p).integralWeight f / t.divisor b) ≤
      (r^2 + 3*m/b^2) * t.integralWeight f +
      ∑ p, ∑ q, (t.twice p q).integralWeight f / (t.divisor b)^2 := by
  intro m
  have hd := t.divisor_pos hb
  have h := t.squares hf (r*t.divisor b)
  have hh : (3*m) * b^2 ≤ 3*m * t.divisor b ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le (le_max_left ..) 2) (by unfold m; positivity)
  have h' : 3*m ≤ (3*m/b^2)*t.divisor b^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact hh
  have ha : (r*t.divisor b)^2+3*m ≤ (r^2+3*m/b^2)*t.divisor b^2 := by
    rw [mul_pow,add_mul]
    exact add_le_add_right h' _
  simp only [← sum_div]
  apply le_of_mul_le_mul_right _ (pow_pos hd 2)
  rw [add_mul,div_mul_cancel₀ _ (pow_pos hd 2).ne',mul_assoc (2*r)]
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right ha (t.integral_range hf).1) _ |>.trans_eq ?_))
  · field_simp
  ring


lemma centered (hf : Repulsive f) {n : ℕ} (hn : Fintype.card ι = n) {b : ℝ} (hb : 0 < b)
    (h : (Fintype.card (Option ι) : ℝ) *
      (∑ t : Tree (Option ι), if (#t.leaves:ℝ) < b then t.integralWeight f else 0) ≤
        ∑ t : Tree (Option ι), t.integralWeight f) (r : ℝ) (hr : 0 ≤ r) :
    2*r*((1-1/(n+1:ℝ))*rooted f (n+1)) ≤
    (r^2+3*(n+1:ℝ)/b^2)*rooted f n + (1+2/b)^2*rooted f (n+2) := by
  have hs := sum_le_sum (s := univ) fun t : Tree ι => fun _ => t.squares_div hf hb r
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_integral hf] at hs
  have a := first_sum hf hb h
  have g := second_sum ι hf hb
  dsimp only at a g
  have u := (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2*r)).trans
    (hs.trans (add_le_add_right g _))
  rw [Fintype.card_option,hn,Nat.cast_add,Nat.cast_one] at u
  apply le_of_mul_le_mul_left _ (show 0 < (n.factorial:ℝ) by positivity)
  linarith only [u]

end
end MayerRatios.Tree
