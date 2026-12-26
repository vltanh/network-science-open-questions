module

public import CliqueSubdivisions.Inversion
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Passage from binomial moments to a Poisson upper tail on a restricted event. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

open Filter Topology


private theorem limit_of_truncations {q A B : ℕ → ℝ} {a b : ℕ → ℕ → ℝ} {y : ℝ}
    (ha : ∀ i, Tendsto (a i) atTop (𝓝 (A i)))
    (hb : ∀ i, Tendsto (b i) atTop (𝓝 (B i)))
    (hA : Tendsto A atTop (𝓝 y)) (hB : Tendsto B atTop (𝓝 0))
    (h : ∀ i n, |a i n - q n| ≤ b i n) : Tendsto q atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 4 := by positivity
  obtain ⟨i,hi,hj⟩ := ((Metric.tendsto_nhds.mp hA (ε/4) he).and
    (Metric.tendsto_nhds.mp hB (ε/4) he)).exists
  filter_upwards [Metric.tendsto_nhds.mp (ha i) (ε/4) he,
      Metric.tendsto_nhds.mp (hb i) (ε/4) he] with n hn hm
  simp only [Real.dist_eq,sub_zero] at hi hj hn hm ⊢
  have hh := h i n
  rw [abs_sub_comm] at hh
  linarith [abs_sub_le (q n) (a i n) y,abs_sub_le (a i n) (A i) y,
    le_abs_self (B i),le_abs_self (b i n - B i)]

private theorem poisson_factor (rate : ℝ) (j i : ℕ) :
    ((j+i).choose j : ℝ) * (rate^(j+i) / (j+i).factorial) =
      rate^j / j.factorial * (rate^i / i.factorial) := by
  have hf : ((j+i).choose j : ℝ) * j.factorial * i.factorial = (j+i).factorial := by
    exact_mod_cast (by simpa using
      (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j i)) :
       (j+i).choose j * j.factorial * i.factorial = (j+i).factorial)
  have hp (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [pow_add,mul_div_assoc',div_mul_div_comm,div_eq_div_iff (hp _)
      (mul_ne_zero (hp _) (hp _))]
  rw [← hf]
  ring

private theorem exponential_sum (r : ℝ) :
    HasSum (fun i : ℕ => r^i / i.factorial) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

private theorem inversion_limit (rate : ℝ) (j : ℕ) :
    Tendsto (fun r => inversion j r (fun i => rate^i / i.factorial)) atTop
      (𝓝 (Real.exp (-rate) * rate^j / j.factorial)) := by
  rw [mul_div_assoc]
  have h := (exponential_sum (-rate)).tendsto_sum_nat.mul_const (rate^j / j.factorial)
  refine h.congr ?_
  intro r
  unfold inversion
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,poisson_factor,neg_pow]
  ring

variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]

theorem restricted_atom (w : ∀ n, Ω n → ℝ) (B : ∀ n, Ω n → Prop)
    (X : ∀ n, Ω n → ℕ) (rate : ℝ) (hw : ∀ n x, 0 ≤ w n x)
    (hm : ∀ i, Tendsto (fun n => moment (w n) (B n) (X n) i)
      atTop (𝓝 (rate^i / i.factorial))) (j : ℕ) :
    Tendsto (fun n => prob (w n) (fun x => B n x ∧ X n x = j))
      atTop (𝓝 (Real.exp (-rate) * rate^j / j.factorial)) := by
  refine limit_of_truncations (a := fun r n => inversion j r (moment (w n) (B n) (X n)))
    (b := fun r n => ((j+r).choose j : ℝ) * moment (w n) (B n) (X n) (j+r))
    (B := fun r => ((j+r).choose j : ℝ) * (rate^(j+r) / (j+r).factorial))
    ?_ ?_ (inversion_limit rate j) ?_ ?_
  · intro r
    unfold inversion
    exact tendsto_finsetSum _ fun i _ => (hm (j+i)).const_mul _
  · exact fun r => (hm (j+r)).const_mul _
  · simp only [poisson_factor]
    simpa using ((exponential_sum rate).summable.tendsto_atTop_zero.const_mul
      (rate^j / j.factorial))
  · exact fun r n => moment_error _ _ _ (hw n) j r

private theorem partition {α : Type} [Fintype α] (w : α → ℝ)
    (B : α → Prop) (X : α → ℕ) (k : ℕ) :
    prob w (fun x => B x ∧ k ≤ X x) =
      moment w B X 0 - ∑ j ∈ range k, prob w (fun x => B x ∧ X x = j) := by
  unfold prob moment
  rw [sum_comm (s := range k),← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hb : B x
  · simp only [hb,true_and,↓reduceIte,Nat.choose_zero_right,Nat.cast_one,mul_one]
    simp only [sum_ite_eq,mem_range]
    rcases le_or_gt k (X x) with h|h
    · simp [h,h.not_gt]
    · simp [h,h.not_ge]
  · simp [hb]

/-- Binomial moments restricted to a high-probability event imply
Poisson upper-tail limits there. The order-zero moment is its probability. -/
theorem restricted_tail (w : ∀ n, Ω n → ℝ) (B : ∀ n, Ω n → Prop)
    (X : ∀ n, Ω n → ℕ) (rate : ℝ) (hw : ∀ n x, 0 ≤ w n x)
    (hm : ∀ i, Tendsto (fun n => moment (w n) (B n) (X n) i)
      atTop (𝓝 (rate^i / i.factorial))) (k : ℕ) :
    Tendsto (fun n => prob (w n) (fun x => B n x ∧ k ≤ X n x))
      atTop (𝓝 (tail rate k)) := by
  simp only [partition,tail]
  have h0 := hm 0
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at h0
  exact h0.sub (tendsto_finsetSum _ fun j _ => restricted_atom w B X rate hw hm j)

end

end CliqueSubdivisions
