module

public import LastCycles.BinGeometry

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {d n m l r I y S M g : ℕ} {z : Bins l y}

lemma shifted_poisson {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    x * trunc d x ≤ (d:ℝ) * trunc (d+1) x := by
  rw [trunc,trunc,Finset.sum_range_succ',mul_add]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' : (j:ℝ)+1 ≤ d := by exact_mod_cast mem_range.mp hj
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  calc
    _ = ((j:ℝ)+1) * (x^j*x / (((j:ℝ)+1)*j.factorial)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hj' (by positivity)

lemma poisson_contact {x : ℝ} (hd : 1 ≤ d) (hx : 0 ≤ x) :
    poisson (d-1) x * (1+x) ≤ d * poisson d x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.succ_sub_one, Nat.cast_succ]
  have h₁ := poisson_order (Nat.le_succ d) hx
  have h₂ := mul_le_mul_of_nonneg_left (shifted_poisson hx d) (Real.exp_pos (-x)).le
  simp only [poisson_eq] at *
  linarith

lemma poisson_decay {x t : ℝ} (hd : 1 ≤ d) (hx : 0 ≤ x) (ht : x ≤ t) :
    poisson (d-1) t * (1+t) ≤
      ((d:ℝ)*polyCost d)*exp (-(4/5*(t-x))) * poisson d x := by
  have h₁ := poisson_contact hd (hx.trans ht)
  have h₂ := mul_le_mul_of_nonneg_left (ratio_mass hd hx ht) (Nat.cast_nonneg d)
  refine h₁.trans ?_
  rw [Real.exp_neg,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  linarith

lemma floor_step (d j : ℕ) :
    poisson d j ≤ exp 1 * poisson d ((j:ℝ)+1) := by
  have hh := poisson_lower_step d (Nat.cast_nonneg j) zero_le_one
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hh
  exact (le_add_of_nonneg_right (mul_nonneg zero_le_one
    (poisson_nonneg _ (Nat.cast_nonneg j)))).trans hh

def multiplier (d m : ℕ) :=
  exp 1 * (2 * charge d m + 40)

def lateFactor (I y M : ℕ) : ℝ :=
  if M = y then 1+(I:ℝ) else 1

lemma lateFactor_one (I y M : ℕ) : 1 ≤ lateFactor I y M := by
  unfold lateFactor
  split
  · exact le_add_of_nonneg_right (by positivity)
  exact le_rfl

lemma lateFactor_pos (I y M : ℕ) : 0 < lateFactor I y M :=
  zero_lt_one.trans_le (lateFactor_one _ _ _)

lemma multiplier_pos (d m : ℕ) : 0 < multiplier d m := by unfold multiplier charge; positivity

lemma ticket_bound (hd : 1 ≤ d) (hn : 0 < n)
    (hy : n * poisson d ((y:ℝ)+1) ≤ 40 * (I:ℝ)) (m : ℕ)
    {j : ℕ} (hj : j ≤ M) (hm : M ≤ y) :
    n * ticket d m n y j 0 * poisson d j ≤ multiplier d m * lateFactor I y M := by
  by_cases h : j = y
  · have he : M = y := by omega
    subst j
    subst M
    rw [ticket,ite_eq_left rfl,mul_one,lateFactor,ite_eq_left rfl,multiplier]
    have h₁ := mul_le_mul_of_nonneg_left (floor_step d y) (Nat.cast_nonneg n)
    have h₂ := mul_le_mul_of_nonneg_left hy (Real.exp_pos 1).le
    have hc : 0 ≤ charge d m := by unfold charge; positivity
    linarith [mul_nonneg (mul_nonneg (Real.exp_pos 1).le hc) (Nat.cast_nonneg I),
      mul_nonneg (Real.exp_pos 1).le hc, Real.exp_pos 1]
  refine le_trans ?_ (le_mul_of_one_le_right (multiplier_pos _ _).le (lateFactor_one _ _ _))
  have hz : 0 < poisson d ((j:ℝ)+1) := poisson_pos hd (by positivity)
  have hc : 0 ≤ charge d m := by unfold charge; positivity
  rw [ticket,ite_eq_right h,sub_zero,min_eq_left (by simp),max_eq_right (by norm_num),price,
    multiplier]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num :
      (0:ℝ) ≤ 40)) (Real.exp_pos 1).le)
  field_simp
  have hh := mul_le_mul_of_nonneg_left (floor_step d j) hc
  linarith

end LastCycles
