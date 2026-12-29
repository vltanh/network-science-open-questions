module

public import SiteClusters.Compound

@[expose] public section
open Finset PowerSeries
open scoped PowerSeries
open scoped Classical
noncomputable section

namespace SiteClusters

variable {V : Type}

private theorem invPow (n : ℕ) :
    (invOneSubPow ℝ 2).val ^ n = (invOneSubPow ℝ (2*n)).val := by
  induction n with
  | zero => simp [invOneSubPow_zero]
  | succ n ih =>
    rw [pow_succ,ih,Nat.mul_succ,invOneSubPow_add]
    rfl

private theorem baseZero (a q : ℝ) : constantCoeff (base a q) = 0 := by simp [base]

/-- Local cluster powers have negative binomial coefficients. See `lem:powers`. -/
theorem convolution (a q : ℝ) (n j : ℕ) :
    coeff n ((base a q)^(j+1)) =
      if j+1 ≤ n then a^(j+1) * q^(n-(j+1)) * (Nat.choose (n+j) (n-(j+1)) : ℝ) else 0 := by
  unfold base
  rw [mul_pow,coeff_mul_X_pow']
  split
  · next h =>
    rw [mul_pow,←map_pow,←map_pow,invPow,coeff_C_mul,coeff_rescale,
      invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℝ _ (by omega),coeff_mk]
    rw [show 2*(j+1)-1+(n-(j+1)) = n+j by omega]
    rw [show 2*(j+1)-1 = n+j - (n-(j+1)) by omega, Nat.choose_symm (by omega)]
    ring
  rfl

/-- Substituting the local generating function into the primitive gives the finite sum. See `thm:sum`. -/
theorem summation (a q s : ℝ) (n : ℕ) :
    coeff n ((prim (n*s)).subst (base a q)) = ∑ j ∈ range n, term a q s n j := by
  have hf : HasSubst (base a q) := HasSubst.of_constantCoeff_zero (baseZero a q)
  rw [coeff_subst' hf]
  rw [finsum_eq_sum_of_support_subset _ (s:=range (n+1))]
  · rw [sum_range_succ']
    have hz : coeff 0 (prim (n*s)) = 0 := by simp [prim]
    rw [hz,zero_smul,add_zero]
    refine sum_congr rfl fun j hj => ?_
    have hle : j+1 ≤ n := mem_range.mp hj
    simp [prim,term,convolution,hle]
  · intro j hj
    change coeff j (prim (n*s)) • coeff n ((base a q)^j) ≠ 0 at hj
    simp only [mem_coe,mem_range]
    by_contra! h
    cases j with
    | zero => omega
    | succ k => simp [convolution,show ¬ k+1 ≤ n by omega] at hj

/-- The closed site probabilities are the coefficients of the implicit equation. See `thm:law`. -/
theorem distribution (p q s : ℝ) (H : ℝ⟦X⟧) (h : equation p q s H) (n : ℕ) :
    coeff n H = siteMass p q s n := by
  let F := base (p*(1-q)^2) q
  let c := Real.exp (-s*p)
  let T : ℝ⟦X⟧ := X * (C c * (scaled s).subst (H-C (1-p)))
  have hH : H = C (1-p) + F.subst T := h
  have hf : constantCoeff F = 0 := baseZero _ _
  have ht : constantCoeff T = 0 := by simp [T]
  have ht' : HasSubst T := HasSubst.of_constantCoeff_zero ht
  have hf' : HasSubst F := HasSubst.of_constantCoeff_zero hf
  have hb : H - C (1-p) = F.subst T := by rw [hH]; abel
  have hT : T = X * (kernel F c s).subst T := by
    rw [kernel,subst_mul ht',subst_C,subst_comp_subst_apply hf' ht',←hb]
    rfl
  rw [hH,map_add]
  cases n with
  | zero =>
    rw [atZero T F ht,coeff_zero_eq_constantCoeff_apply F,hf]
    simp [siteMass]
  | succ n =>
    rw [compound F T c s hf hT,coeff_C,ite_eq_right (Nat.succ_ne_zero _),zero_add]
    unfold F
    rw [summation]
    simp only [siteMass,Nat.succ_ne_zero,ite_false,c]

end SiteClusters
