module

public import LateClique.Loss

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d k i I j t : ℕ} {G : Graph V} {x y : ℝ}

def polyCost (d : ℕ) : ℝ := d * 10^d

def highMass (d m I : ℕ) (y : ℝ) : Prop :=
  64 * polyCost d * I ≤ m * poisson d y

lemma polyCost_pos (hd : 1 ≤ d) : 0 < polyCost d := by unfold polyCost; positivity

lemma ratio_trunc (hd : 1 ≤ d) (hx : 0 ≤ x) (hy : x ≤ y) :
    trunc d y ≤ polyCost d * exp ((y-x)/5) * trunc d x := by
  have ht : 1 ≤ trunc d x := by
    have h := single_le_sum (f := fun j => x^j / (j.factorial:ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (show 0 < d from hd))
    simpa only [trunc,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] using h
  have hz := sub_nonneg.mpr hy
  have he : 1 ≤ exp ((y-x)/5) := Real.one_le_exp_iff.mpr (by positivity)
  have h (i) (hi : i ∈ range d) :
      y^i / i.factorial ≤ 10^d * exp ((y-x)/5) * trunc d x := by
    have hi' := (mem_range.mp hi).le
    by_cases hlarge : y ≤ 2*x
    · calc
        _ ≤ (2*x)^i / i.factorial :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (hx.trans hy) hlarge i) (by positivity)
        _ = 2^i * (x^i / i.factorial) := by rw [mul_pow,mul_div_assoc]
        _ ≤ 10^d * exp ((y-x)/5) * trunc d x := by
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) he)
            exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 10) i).trans
              (pow_le_pow_right₀ (by norm_num) hi')
          exact single_le_sum (f := fun j => x^j / (j.factorial:ℝ)) (fun _ _ => by positivity) hi
    calc
      _ ≤ (10*((y-x)/5))^i / i.factorial :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (hx.trans hy) (by linarith) i) (by positivity)
      _ = 10^i * (((y-x)/5)^i / i.factorial) := by rw [mul_pow,mul_div_assoc]
      _ ≤ 10^d * exp ((y-x)/5) * trunc d x := by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ht)
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hi')
          (Real.pow_div_factorial_le_exp _ (by positivity) _) (by positivity) (by positivity)
  refine le_trans (sum_le_sum h) ?_
  rw [sum_const,card_range,nsmul_eq_mul,polyCost]
  exact le_of_eq (by ring)

lemma drift_nonneg (hI : 1 ≤ I) (hi : I ≤ i) : 0 ≤ drift I i := by
  have h : (I:ℝ) ≤ i := by exact_mod_cast hi
  unfold drift
  exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (by positivity)).mpr h))

lemma ratio_mass (hd : 1 ≤ d) (hx : 0 ≤ x) (hy : x ≤ y) :
    poisson d y * exp (4/5*(y-x)) ≤ polyCost d * poisson d x := by
  rw [poisson_eq,poisson_eq]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ratio_trunc hd hx hy) (Real.exp_pos _).le)
    (Real.exp_pos _).le) ?_
  have he : exp (-y) * exp ((y-x)/5) * exp (4/5*(y-x)) = exp (-x) := by
    rw [← Real.exp_add,← Real.exp_add,show -y+(y-x)/5+4/5*(y-x) = -x by ring]
  exact le_of_eq (by rw [← he]; ring)

lemma exp_drift (hI : 1 ≤ I) (hi : I ≤ i) (b : ℕ) :
    exp (4/5*(y-(y+(-(drift I i)-b)))) = (i:ℝ)/I * exp (4/5*b) := by
  have hi' := hI.trans hi
  have he : 4/5*(y-(y+(-(drift I i)-b))) = log ((i:ℝ)/I) + 4/5*b := by
    unfold drift
    ring
  rw [he,Real.exp_add,Real.exp_log (by positivity)]

lemma high_later {m b : ℕ} (hd : 1 ≤ d) (hI : 1 ≤ I) (hi : I ≤ i)
    (hm : highMass d m I y) (hx : 0 ≤ y+(-(drift I i)-b)) :
    64*(i:ℝ) * (1+4/5*b) ≤ m * poisson d (y+(-(drift I i)-b)) := by
  apply (mul_le_mul_iff_right₀ (polyCost_pos hd)).mp
  have hr := mul_le_mul_of_nonneg_left (ratio_mass (y:=y) hd hx (by linarith [drift_nonneg hI hi]))
    (Nat.cast_nonneg m)
  rw [exp_drift hI hi] at hr
  refine le_trans ?_ (hr.trans (le_of_eq (by ring)))
  unfold highMass at hm
  have hp := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ (i:ℝ)/I * exp (4/5*b) by positivity)
  rw [mul_assoc (m:ℝ)] at hp
  refine le_trans ?_ hp
  have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4/5*b))
    (show 0 ≤ 64*polyCost d*(i:ℝ) from by have := polyCost_pos hd; positivity)
  rw [show 64*polyCost d*I*((i:ℝ)/I*exp (4/5*b)) = 64*polyCost d*i * exp (4/5*b)
    by field_simp]
  linarith

lemma exp_nat_bound (n : ℕ) : exp (-(n:ℝ)) ≤ (1/2)^n := by
  have h : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have h' := pow_le_pow_left₀ (Real.exp_pos _).le h n
  rwa [← Real.exp_natCast_mul,show (n:ℝ)*(-1) = -n by ring] at h'

lemma dyadic_sum (S : Finset ℕ) : ∑ i ∈ S, (1/2:ℝ)^i ≤ 2 := by
  obtain ⟨N,hN⟩ := exists_nat_subset_range S
  apply le_trans (sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => by positivity))
  linarith [geom_sum_mul (1/2:ℝ) N,show 0 ≤ (1/2:ℝ)^N by positivity]

lemma high_tail {m b : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hI : k ≤ I) (hi : I ≤ i)
    (hm : highMass d m I y) (hx : 0 ≤ y+(-(drift I i)-b)) :
    exp (2*k*((b:ℝ)+1)) * shortfall d m (y+(-(drift I i)-b)) (2*i+1) (1/2) ≤
      (1/2)^i * (1/2)^b := by
  have h := high_later hd (hk.trans hI) hi hm hx
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hi' : (k:ℝ) ≤ i := by exact_mod_cast hI.trans hi
  unfold shortfall
  refine le_trans ?_ (mul_le_mul (exp_nat_bound i) (exp_nat_bound b)
    (Real.exp_pos _).le (by positivity))
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg b),
    mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg b)]

end LateClique
