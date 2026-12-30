module

public import MayerRatios.DecayMass

@[expose] public section

namespace MayerRatios.Decay

open Finset
open scoped Classical
noncomputable section

variable {n m : ℕ} {u : ℕ → ℝ} {B : ℝ}

private lemma slope (hb : 0 ≤ B)
    (h : ∀ j, n-m ≤ j → u (j+2) - u (j+1) ≤ u (j+1) - u j + B)
    {i k : ℕ} (hi : n-m ≤ i) (hk : k ≤ m) :
    u (i+k+1) - u (i+k) ≤ u (i+1) - u i + m * B := by
  have hstep (l : ℕ) : u (i+l+1) - u (i+l) ≤ u (i+1) - u i + l * B := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.cast_succ,← Nat.add_assoc]
      exact (h (i+l) (by omega)).trans (by linarith)
  exact (hstep k).trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hk : (k:ℝ) ≤ m) hb) _)

/-- Across a window on one side of n the initial slope has favorable sign.
The upper second difference controls the entire loss there. -/
lemma nearby (hm : m ≤ n) (hb : 0 ≤ B)
    (h : ∀ j, n-m ≤ j → u (j+2) - u (j+1) ≤ u (j+1) - u j + B) :
    ∃ k : ℕ, ∀ j, j < m → u (k+j) ≤ u n + m^2 * B := by
  have telesc (i q : ℕ) :
      ∑ l ∈ range q, (u (i+l+1) - u (i+l)) = u (i+q) - u i := by
    simpa only [Nat.add_zero,← Nat.add_assoc] using sum_range_sub (fun l => u (i+l)) q
  have loss {q : ℕ} (hq : q ≤ m) : q * ((m:ℝ)*B) ≤ m^2 * B := by
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (q:ℝ) ≤ m)
      (by positivity : 0 ≤ (m:ℝ)*B)).trans ?_
    rw [sq,mul_assoc]
  rcases le_total (u (n+1)) (u n) with hs|hs
  · refine ⟨n,fun j hj => ?_⟩
    have hs' : ∑ i ∈ range j, (u (n+i+1) - u (n+i)) ≤ ∑ _i ∈ range j, m*B := by
      refine sum_le_sum fun i hi => ?_
      exact (slope hb h (i := n) (Nat.sub_le _ _) ((mem_range.mp hi).trans hj).le).trans
        (add_le_of_nonpos_left (sub_nonpos.mpr hs))
    rw [telesc,sum_const,card_range,nsmul_eq_mul] at hs'
    linarith only [hs',loss hj.le]
  · refine ⟨n-m,fun j hj => ?_⟩
    have hs' : ∑ _i ∈ range (m-j), -(m*B) ≤
        ∑ i ∈ range (m-j), (u (n-m+j+i+1) - u (n-m+j+i)) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have h₀ := slope hb h (i := n-m+j+i) (k := m-j-i) (by omega) (by omega)
      rw [show n-m+j+i+(m-j-i) = n by omega] at h₀
      linarith only [h₀,hs]
    rw [telesc,sum_const,card_range,nsmul_eq_mul,mul_neg,show n-m+j+(m-j) = n by omega] at hs'
    linarith only [hs',loss (Nat.sub_le m j)]

lemma width (hn : 5 ≤ n) :
    let m := ⌊Real.sqrt (n+1:ℝ)⌋₊
    0 < m ∧ 2*m ≤ n ∧ (m:ℝ)^2 ≤ n+1 ∧
      Real.sqrt (Real.sqrt (n+1:ℝ)) ≤ 2 * Real.sqrt m := by
  intro m
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hm₀ : 0 < m := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr (by simp))
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm₀
  have hm₂ : (m:ℝ) ≤ Real.sqrt (n+1:ℝ) := Nat.floor_le (by positivity)
  have hm₃ : (m:ℝ)^2 ≤ n+1 := (Real.le_sqrt (by positivity) (by positivity)).mp hm₂
  have hm₄ : Real.sqrt (n+1:ℝ) < (m:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨hm₀,?_,hm₃,?_⟩
  · have h : 2 * (m:ℝ) ≤ n := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith
    exact_mod_cast h
  · rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    linarith

end
end MayerRatios.Decay
