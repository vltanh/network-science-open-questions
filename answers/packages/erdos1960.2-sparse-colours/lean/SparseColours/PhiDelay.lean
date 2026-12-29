module

public import SparseColours.Entropy

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {L : ℕ} {t : ℝ}
open Real (exp)

lemma phi_jump (ht : 0 ≤ t) {g : ℝ} (hg : 0 ≤ g) :
    phi 1 (exp (t * (1+g))) ≤ exp t * phi 1 (exp (t*g)) +
      t^2 * exp t * (1+g) := by
  have h₁ : exp t - 1 ≤ t * exp t := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
    linarith only [h]
  have h₂ : exp t - 1 - t ≤ t^2 * exp t := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₁ ht]
  rw [mul_add,mul_one,Real.exp_add]
  simp only [phi,Real.log_one,Real.log_exp,Real.log_mul (Real.exp_pos t).ne'
    (Real.exp_pos (t*g)).ne']
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (mul_nonneg ht hg)]

variable (q : ℕ) [NeZero q] (r : ℕ)

lemma phi_prefix (ht : 0 ≤ t) (x : Graph V) (e : Pair V) {g h : ℝ} (hg : 0 ≤ g)
    (he : r < opt q (e ::ₘ x) → h = 0) :
    phi (exp (t * (feasible q r (e ::ₘ x) + h))) (exp (t * (feasible q r x + g))) ≤
      exp t * phi (exp (t*h)) (exp (t*g)) +
        t^2 * exp t * (charged q r x e *
          ((feasible q r x + g) - (feasible q r (e ::ₘ x) + h))) := by
  rw [← charged_difference]
  by_cases h' : opt q (e ::ₘ x) ≤ r
  · simp only [feasible,ite_eq_left h',ite_eq_left
      ((opt_mono q (Multiset.le_cons_self x e)).trans h'),mul_add,mul_one,
      phi_shift,sub_self,zero_mul,mul_zero,add_zero,le_refl]
  · have h₀ := he (lt_of_not_ge h')
    rw [feasible,ite_eq_right h',h₀]
    by_cases h₁ : opt q x ≤ r
    · simpa only [feasible,ite_eq_left h₁,zero_add,mul_zero,Real.exp_zero,sub_zero,one_mul]
        using phi_jump ht hg
    · simp only [feasible,ite_eq_right h₁,zero_add,mul_zero,Real.exp_zero,sub_self,
        zero_mul,add_zero]
      exact le_mul_of_one_le_left (phi_nn zero_lt_one (Real.exp_pos _))
        (Real.one_le_exp_iff.mpr ht)

lemma failed_total {x : Graph V} (h : r < opt q x) (ω : Fin L → Pair V) :
    total (feasible q r) x ω = 0 := by
  induction L generalizing x with
  | zero => simp [total,history,feasible,not_le.mpr h]
  | succ L ih =>
    rw [total_succ,ih (h.trans_le (opt_mono q (Multiset.le_cons_self x (ω 0))))]
    simp [feasible,not_le.mpr h]

def htExp (t : ℝ) (x : Graph V) (ω : Fin L → Pair V) :=
  exp (t * total (feasible q r) x ω)

def testCost (t : ℝ) (x : Graph V) (ω : Fin L → Pair V) :=
  avg fun e => phi (htExp q r t (e ::ₘ x) ω) (htExp q r t x ω)

lemma common_delay (hn : 2 ≤ Fintype.card V) (x : Graph V) (ω : Fin L → Pair V) :
    avg (fun e => charged q r x e *
      (total (feasible q r) x ω - total (feasible q r) (e ::ₘ x) ω)) ≤
      activity q r x * total (activity q r) x ω := by
  simp only [total_difference,mul_sum,avg_sum]
  unfold total
  rw [mul_sum]
  exact sum_le_sum fun i _ => charged_product q hn r x (history x ω i)



lemma testCost_init (hn : 2 ≤ Fintype.card V) (ht : 0 ≤ t) (x : Graph V)
    (ω : Fin 0 → Pair V) :
    testCost q r t x ω ≤ t^2 * exp t * (activity q r x * total (activity q r) x ω) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (common_delay q r hn x ω)
    (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le))
  rw [← mul_avg]
  apply avg_le
  intro e
  have h := phi_prefix q r ht x e (h := 0) (g := 0) le_rfl (fun _ => rfl)
  have hp : phi (exp (t*0)) (exp (t*0)) = 0 := by simp [phi]
  simpa [htExp,total,history,hp,show phi 1 1 = 0 by simp [phi]] using h

lemma testCost_prepend (hn : 2 ≤ Fintype.card V) (ht : 0 ≤ t) (x : Graph V)
    (a : Pair V) (ω : Fin L → Pair V) :
    let τ := (Fin.consEquiv (fun _ : Fin (L+1) => Pair V)) (a,ω)
    testCost q r t x τ ≤ exp t * testCost q r t (a ::ₘ x) ω +
      t^2 * exp t * (activity q r x * total (activity q r) x τ) := by
  intro τ
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (common_delay q r hn x τ)
    (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)))
  unfold testCost
  rw [← mul_avg,← mul_avg,← avg_add]
  apply avg_le
  intro e
  simp only [htExp,τ,total_prepend,Multiset.cons_swap a e x]
  apply phi_prefix q r ht x e (sum_nonneg fun _ _ => feasible_nonneg _ _ _)
  intro h
  rw [Multiset.cons_swap]
  exact failed_total q r (h.trans_le (opt_mono q (Multiset.le_cons_self _ _))) ω

def omission (t : ℝ) (L : ℕ) (x : Graph V) :=
  avg fun ω : Fin L → Pair V => testCost q r t x ω

lemma testCost_bound (hn : 2 ≤ Fintype.card V) (ht : 0 ≤ t) (L : ℕ) (x : Graph V) :
    timeWeight t x * omission q r t L x ≤
      t^2 * exp t * triangle (firstTime q r t) (activity q r) (L+1) x := by
  let _ := pair_nonempty hn
  induction L generalizing x with
  | zero =>
    have h := avg_le (testCost_init q r hn ht x)
    rw [mul_avg,mul_avg,mean_total] at h
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
    simp only [triangle,avg_const,firstTime]
    unfold timeWeight
    exact le_of_eq (by ring)
  | succ L ih =>
    unfold omission
    rw [avg_prepend]
    have h := avg_le (fun a => avg_le fun ω : Fin L → Pair V =>
      testCost_prepend q r hn ht x a ω)
    simp only [avg_add,mul_avg] at h
    rw [← avg_prepend (fun ω : Fin (L+1) → Pair V => total (activity q r) x ω),
      mean_total] at h
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
    have hh := avg_le (fun a => ih (a ::ₘ x))
    simp only [omission,time_step,mul_avg] at hh
    rw [triangle,firstTime]
    unfold timeWeight at *
    linarith only [hh]

end SparseColours.Occ
