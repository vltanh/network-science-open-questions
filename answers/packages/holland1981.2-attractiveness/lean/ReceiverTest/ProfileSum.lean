module

public import ReceiverTest.IntegerLog
public import ReceiverTest.Pointwise

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Margins

variable {n : ℕ}

private lemma sum_pairing (z : Fin n → Fin n → ℝ) (a b u v : Fin n → ℝ)
    (hr : ∀ i, ∑ j, z i j = u i) (hc : ∀ j, ∑ i, z i j = v j) :
    (∑ i, ∑ j, z i j*(a i + b j)) = (∑ i, u i*a i) + ∑ j, v j*b j := by
  simp only [mul_add,sum_add_distrib]
  rw [sum_comm (f := fun i j => z i j*b j)]
  simp only [← sum_mul, hr, hc]

lemma linear_sum (A : Digraph n) (y : Fin n → Fin n → ℝ)
    (u v a b : Fin n → ℝ) (hu : ∀ i, ∑ j, y i j = u i)
    (hv : ∀ j, ∑ i, y i j = v j)
    (hr : ∀ i, u i + paired A i = out A i)
    (hc : ∀ j, (v j + paired A j)*b j = incoming A j * b j) :
    (∑ i, ∑ j, linear A y a b i j) =
      (∑ i, out A i * a i) + ∑ j, incoming A j * b j := by
  have hr' (i) : ∑ j, (y i j + both A i j) = out A i := by
    rw [sum_add_distrib,hu]
    exact hr i
  have hc' (j) : ∑ i, (y i j + both A i j) = v j + paired A j := by
    rw [sum_add_distrib,hv, paired]
    exact congrArg (v j + ·) (sum_congr rfl fun i _ => both_symm A i j)
  unfold linear
  rw [sum_pairing _ _ _ _ _ hr' hc']
  simp only [hc]

lemma fit_sum (A : Digraph n) (z y : Fin n → Fin n → ℝ)
    (u v a b : Fin n → ℝ) (ρ : ℝ)
    (hu : ∀ i, ∑ j, y i j = u i) (hv : ∀ j, ∑ i, y i j = v j)
    (hr : ∀ i, u i + paired A i = out A i)
    (hc : ∀ j, (v j + paired A j)*b j = incoming A j * b j)
    {r : ℝ} (h : ∀ i j, linear A y a b i j + linear A y a b j i +
      both A i j * ρ - logPartition a b ρ i j ≤
      allowance A z y r i j + allowance A z y r j i) :
    fitLog A a b ρ ≤ ∑ i, ∑ j, allowance A z y r i j := by
  have hp := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => h i j
  simp only [sum_sub_distrib,sum_add_distrib] at hp
  rw [sum_comm (f := fun i j => linear A y a b j i),
    sum_comm (f := fun i j => allowance A z y r j i),
    linear_sum A y u v a b hu hv hr hc] at hp
  unfold fitLog likelihood off
  simp only [Real.log_exp]
  simp only [out,incoming,both,logPartition,Real.exp_add,← sum_mul] at hp
  linarith only [hp]

lemma product_pairing (y : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) {T : ℝ} (ht : 0 < T) (su : ∑ i, u i = T)
    (hu : ∀ i, ∑ j, y i j = u i) (hv : ∀ j, ∑ i, y i j = v j)
    (hz : ∀ i j, u i*v j/T = 0 → y i j = 0) :
    (∑ i, ∑ j, y i j*Real.log (u i*v j/T)) =
      (∑ i, f (u i)) + (∑ j, f (v j)) - f T := by
  have fact (i j) : y i j*Real.log (u i*v j/T) =
      y i j*(Real.log (u i)+Real.log (v j)) - y i j*Real.log T := by
    by_cases h : u i*v j = 0
    · rw [hz i j (by rw [h, zero_div])]
      simp
    · obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
      rw [Real.log_div h ht.ne', Real.log_mul ha hb,mul_sub]
  simp only [fact,sum_sub_distrib]
  rw [sum_pairing y (fun i => Real.log (u i)) (fun j => Real.log (v j)) u v hu hv]
  simp only [← sum_mul,hu,su,f]

lemma cost_sum (A : Digraph n) (y : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) {T h : ℝ} (ht : 0 < T)
    (su : ∑ i, u i = T) (sv : ∑ j, v j = T)
    (hu : ∀ i, ∑ j, y i j = u i) (hv : ∀ j, ∑ i, y i j = v j)
    (hz : ∀ i j, u i*v j/T = 0 → y i j = 0)
    (hp : (∑ i, ∑ j, if locked A i j then u i*v j/T else 0) ≤ h) :
    (∑ i, ∑ j, allowance A (fun i j => u i*v j/T) y (h/T) i j) ≤
      fullValue u v T + 5*h := by
  have hs : (∑ i, ∑ j, u i*v j/T) = T := by
    simp only [← sum_div,← mul_sum,sv,mul_div_cancel_right₀ _ ht.ne',su]
  simp only [allowance,cost,sum_add_distrib,sum_sub_distrib]
  rw [product_pairing y u v ht su hu hv hz]
  simp only [← mul_sum,hs,hu,su]
  have h₁ : 4/3*(h/T)*T = 4/3*h := by rw [mul_assoc,div_mul_cancel₀ _ ht.ne']
  have h₂ : 8/3*(h/T)*T = 8/3*h := by rw [mul_assoc,div_mul_cancel₀ _ ht.ne']
  unfold fullValue
  linarith only [hp,h₁,h₂]

end Margins

end ReceiverTest
