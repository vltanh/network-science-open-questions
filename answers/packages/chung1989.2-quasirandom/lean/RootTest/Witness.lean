module

public import RootTest.Scaling

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RootTest

variable {V : Type}

private theorem start (a r s : ℕ) (hr : 0 < r)
    (x : ℝ) (hx : 0 < x) (ht : x ≤ 1) (he : (s : ℝ)*x = 1/4) :
    opposite a r s x ≤ same a r s x := by
  let u := x^a
  let v := x^(a+1)
  have hu : 0 < u := pow_pos hx _
  have hv : 0 < v := pow_pos hx _
  have hu' : u ≤ 1 := pow_le_one₀ hx.le ht
  have hv' : v ≤ 1 := pow_le_one₀ hx.le ht
  have hs' : (s : ℝ)*v = u/4 := by
    unfold u v
    rw [pow_succ, mul_comm (x^a), ← mul_assoc, he]
    ring
  have hlo : 1 ≤ same a r s x := by
    change 1 ≤ (1+u)^r * (1-v)^s
    have ht₁ : 1+u ≤ (1+u)^r := by
      simpa using pow_le_pow_right₀ (show 1 ≤ 1+u by linarith) (show 1 ≤ r by omega)
    have ht₂ : 1-u/4 ≤ (1-v)^s := by
      have h := one_add_mul_le_pow (a := -v) (by linarith) s
      rw [mul_neg, hs', ← sub_eq_add_neg, ← sub_eq_add_neg] at h
      exact h
    exact le_trans (by nlinarith : (1:ℝ) ≤ (1+u)*(1-u/4))
      (mul_le_mul ht₁ ht₂ (by linarith) (by positivity))
  have hprod : same a r s x * opposite a r s x ≤ 1 := by
    change (1+u)^r*(1-v)^s*((1-u)^r*(1+v)^s) ≤ 1
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow]
    apply le_trans (mul_le_of_le_one_left
      (pow_nonneg (by nlinarith) _) (pow_le_one₀ (by nlinarith) (by nlinarith)))
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hop : 0 ≤ opposite a r s x :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hu') _) (pow_nonneg (by positivity) _)
  exact (le_mul_of_one_le_left hop hlo).trans (hprod.trans hlo)

private theorem finish (a r s : ℕ) (ha : 2 ≤ a) (hs : 2*r ≤ s) :
    same a r s (3/5) ≤ opposite a r s (3/5) := by
  let u := (3/5 : ℝ)^a
  let v := (3/5 : ℝ)^(a+1)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 9/25 := by
    have h := pow_le_pow_of_le_one (a := (3/5 : ℝ)) (by norm_num) (by norm_num) ha
    norm_num at h
    exact h
  have hev : v = u*(3/5) := pow_succ _ _
  have hv : 0 < v := by unfold v; positivity
  have hv' : v ≤ 1 := by linarith
  have hab : (1+u)*(1-v)^2 ≤ (1-u)*(1+v)^2 := by
    rw [hev]
    have h : 0 ≤ u*(5-9*u^2) := mul_nonneg hu.le (by nlinarith)
    linarith
  have hh := pow_le_pow_left₀ (by positivity) hab r
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hh
  change (1+u)^r*(1-v)^s ≤ (1-u)^r*(1+v)^s
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (sub_nonneg.mpr hv') (by linarith) hs) (by positivity))
    (hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hs)
      (pow_nonneg (by linarith) _)))

/-- The two spin values agree at a nonzero parameter below three fifths. See `thm:cancel`. -/
theorem cancellation (a r s : ℕ) (ha : 2 ≤ a) (hr : 0 < r) (hs : 2*r ≤ s) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 3/5 ∧ same a r s x = opposite a r s x := by
  let u := 1/(4*(s : ℝ))
  have hp : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hpu : 0 < u := by unfold u; positivity
  have hu : u ≤ 3/5 := by unfold u; rw [div_le_iff₀ (by positivity)]; linarith
  have he : (s : ℝ)*u = 1/4 := by unfold u; field_simp
  let f := fun x => same a r s x - opposite a r s x
  have hf : Continuous f := by unfold f same opposite; fun_prop
  have hz : 0 ∈ Set.Icc (f (3/5)) (f u) :=
    ⟨sub_nonpos.mpr (finish a r s ha hs), sub_nonneg.mpr (start a r s hr u hpu (by linarith) he)⟩
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' hu hf.continuousOn hz
  exact ⟨x, hpu.trans_le hx.1, hx.2, sub_eq_zero.mp hx'⟩

/-- A common scale realizes the prescribed half-density target. See `lem:normalize`. -/
theorem normalize (a r s e : ℕ) (ha : 2 ≤ a) (hr : 0 < r) (he : 2*r ≤ e)
    (x C : ℝ) (hx : 0 < x) (hu : x ≤ 3/5) (hC : 1 ≤ C) :
    ∃ b : ℝ, 0 < b ∧ b*(1+x) ≤ 1 ∧ b^e*C*opposite a r s x = (1/2 : ℝ)^e := by
  have he' : e ≠ 0 := by omega
  have hu' : x^a ≤ 9/25 :=
    (pow_le_pow_of_le_one hx.le (show x ≤ 1 by linarith) ha).trans
      (by nlinarith)
  have hop : (4/5 : ℝ)^e ≤ opposite a r s x := by
    have h : (4/5 : ℝ)^e ≤ (4/5)^(2*r) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) he
    rw [pow_mul] at h
    exact h.trans ((pow_le_pow_left₀ (by norm_num) (by linarith : (4/5 : ℝ)^2 ≤ 1-x^a) r).trans
      (le_mul_of_one_le_right (pow_nonneg (by linarith) _)
        (one_le_pow₀ (by linarith [pow_pos hx (a+1)]))))
  let f := fun b : ℝ => b^e*C*opposite a r s x
  have h0 : f 0 = 0 := by simp [f, he']
  have hl : (1/2 : ℝ)^e ≤ f (5/8) := by
    rw [show (1/2 : ℝ) = 5/8*(4/5) by norm_num, mul_pow]
    exact mul_le_mul (le_mul_of_one_le_right (by positivity) hC) hop (by positivity)
      (mul_nonneg (by positivity) (by linarith))
  have hf : Continuous f := by unfold f; fun_prop
  have hz : (1/2 : ℝ)^e ∈ Set.Icc (f 0) (f (5/8)) :=
    ⟨by rw [h0]; positivity, hl⟩
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 5/8) hf.continuousOn hz
  refine ⟨b, lt_of_le_of_ne hb.1 ?_, ?_, hb'⟩
  · intro h
    rw [← h, h0] at hb'
    exact (by positivity : 0 < (1/2 : ℝ)^e).ne hb'
  · nlinarith [hb.1, hb.2]

end RootTest
