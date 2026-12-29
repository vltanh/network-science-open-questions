module

public import RootTest.Witness

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RootTest

variable {V : Type}

/-- A nonzero row difference yields a uniform fourth-cycle discrepancy. See `lem:gap`. -/
theorem gap (e : ℕ) (he : 2 ≤ e) (A q δ v : ℝ) (hA : 0 < A)
    (hd : δ^2 ≤ A*q) (hv : 0 < v)
    (hb : (1/2 : ℝ)^(e-2)*v ≤ (e : ℝ)^3*δ*v) :
    isolation e A ≤ q^4 := by
  have he' : (0:ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have hp := le_of_mul_le_mul_right hb hv
  have hh := pow_le_pow_left₀ (by positivity) hp 2
  rw [mul_pow, ← pow_mul (e : ℝ)] at hh
  have ht : ((1/2 : ℝ)^(e-2))^2 ≤ q*((e : ℝ)^6*A) := by
    calc
      _ ≤ (e : ℝ)^6*δ^2 := hh
      _ ≤ (e : ℝ)^6*(A*q) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by ring
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr ht) _

/-- A discrepancy gap survives finite sampling with the stated collision allowance. See `thm:sample`. -/
theorem sampleObstruction (I : Type) [Fintype I] (w Q M : I → ℝ)
    (k K η : ℝ) (hk : 1 ≤ k) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hq : η - 6/k^2 ≤ ∑ i, w i * Q i) (hm : ∑ i, w i * M i ≤ K/k^2) :
    ∃ i, η ≤ Q i - k*M i + (K+6)/k := by
  have hp : 0 < k := by linarith
  have hb : η ≤ ∑ i, w i * (Q i - k*M i + (K+6)/k) := by
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      show ∀ i, w i*(k*M i) = k*(w i*M i) from fun i => by ring, ← mul_sum, ht]
    have h₁ : k * (∑ i, w i*M i) ≤ K/k := by
      apply le_trans (mul_le_mul_of_nonneg_left hm hp.le)
      exact le_of_eq (by field_simp)
    have h₂ : 6/k^2 ≤ 6/k := by
      apply div_le_div_of_nonneg_left (by norm_num) hp
      nlinarith
    rw [add_div]
    linarith
  by_contra! hn
  have hj : ∃ i, 0 < w i := by
    by_contra! hu
    have hz := sum_nonpos (fun i (_ : i ∈ (univ : Finset I)) => hu i)
    linarith
  obtain ⟨i, hi⟩ := hj
  have hh : (∑ j, w j*(Q j - k*M j + (K+6)/k)) < ∑ j, w j*η :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hn j).le (hw j))
      ⟨i,mem_univ _, mul_lt_mul_of_pos_left (hn i) hi⟩
  rw [← sum_mul,ht,one_mul] at hh
  exact hh.not_ge hb

end RootTest
