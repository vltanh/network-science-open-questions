module

public import DimerLimit.Shrink

@[expose] public section

open Finset

namespace DimerLimit

open Real

variable {V : Type*} {G M N : Edges V} {S e : Finset V}
    {x y z w b : Finset V → ℝ} {L : ℝ} {F H : Finset (Edges V)}
variable {a m : ℕ} {I : Type*} {c : Finset V → I} {r : I → ℝ}
variable {k : ℕ} {D : ℝ}

noncomputable def limitPrice (a k m : ℕ) := budget (a+2+k) m

noncomputable def errorTerm (a k m : ℕ) := 10 * radius k * limitPrice a k m

theorem limit_pos (a k m : ℕ) : 0 < limitPrice a k m := budget_pos _ _

theorem error_pos (a k m : ℕ) : 0 < errorTerm a k m :=
  mul_pos (mul_pos (by norm_num) (radius_pos _)) (limit_pos _ _ _)

theorem price_step (a k m : ℕ) :
    limitPrice a (k+1) m ≤ (3/2) * limitPrice a k m := by
  unfold limitPrice budget
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  nlinarith [sq_nonneg ((a:ℝ)+k), Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) k]

theorem radius_step (k : ℕ) : radius (k+1) = radius k / 2 := by
  simp [radius,pow_succ,div_eq_mul_inv,mul_comm]

theorem rate_base (a k m : ℕ) :
    radius k * (limitPrice a k m + limitPrice a k m) ≤ errorTerm a k m := by
  unfold errorTerm
  linarith [mul_pos (radius_pos k) (limit_pos a k m)]

theorem rate_step (a k m : ℕ) :
    radius k * (limitPrice a k m + limitPrice a (k+1) m) +
      errorTerm a (k+1) m ≤ errorTerm a k m := by
  unfold errorTerm
  rw [radius_step]
  linarith [mul_le_mul_of_nonneg_left (price_step a k m) (radius_pos k).le]

theorem rate_decay (a k m : ℕ) :
    errorTerm a (k+1) m ≤ (3/4) * errorTerm a k m := by
  unfold errorTerm
  rw [radius_step]
  linarith [mul_le_mul_of_nonneg_left (price_step a k m) (radius_pos k).le]

theorem price_room (G : Edges V) (y : Finset V → ℝ) (a k m : ℕ) :
    ∃ j : ℕ, Box G y (limitPrice a (k+j) m) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (∑ e ∈ G, |y e|)
  refine ⟨j,?_⟩
  intro e he
  refine ((single_le_sum (f := fun e => |y e|) (fun _ _ => abs_nonneg _) he).trans
    hj.le).trans (le_trans ?_ (linear_budget (a+2+(k+j)) m))
  exact_mod_cast (show j ≤ a+2+(k+j) by omega)

theorem dot_change (h : Box G y L) (x z : Finset V → ℝ) :
    prodSum G x y - prodSum G z y ≤ L * ∑ e ∈ G, |z e - x e| := by
  rw [prodSum,prodSum,← sum_sub_distrib,mul_sum]
  refine sum_le_sum ?_
  intro e he
  rw [← sub_mul,abs_sub_comm,mul_comm L]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (h e he) (abs_nonneg _)))

theorem cost_change (h : Box G y L) (x z : Finset V → ℝ) :
    cost G z y ≤ cost G x y + L * ∑ e ∈ G, |z e - x e| := by
  unfold cost
  linarith [dot_change h x z]

theorem gap_estimate (h : Box G y L) (other : Box G z D)
    (near : cost G w y ≤ cost G w z) :
    cost G x y ≤ cost G x z + (L + D) * ∑ e ∈ G, |w e - x e| := by
  have cmp := cost_change h w x
  simp_rw [abs_sub_comm (x _) (w _)] at cmp
  rw [add_mul]
  linarith [cost_change other x w]

end DimerLimit
