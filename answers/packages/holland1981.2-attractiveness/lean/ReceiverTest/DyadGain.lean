module

public import ReceiverTest.Network

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

variable {n : ℕ}

private lemma pair_nonpos (i j : Bool) (u v r : ℝ) :
    (if i then 1 else 0 : ℝ)*u + (if j then 1 else 0 : ℝ)*v +
      (if i then 1 else 0 : ℝ)*(if j then 1 else 0 : ℝ)*r ≤
      Real.log (1 + Real.exp u + Real.exp v + Real.exp r*Real.exp u*Real.exp v) := by
  rw [← Real.log_exp ((if i then 1 else 0 : ℝ)*u + _ + _)]
  apply Real.log_le_log (Real.exp_pos _)
  cases i <;> cases j <;> simp [Real.exp_add] <;>
    nlinarith [Real.exp_pos u, Real.exp_pos v, Real.exp_pos r,
      show 0 < Real.exp r * Real.exp u * Real.exp v by positivity]

lemma fitLog_nonpos (A : Digraph n) (u v : Fin n → ℝ) (ρ : ℝ) :
    fitLog A u v ρ ≤ 0 := by
  let f := fun i j => arc A i j * (u i + v j)
  let m := fun i j => arc A i j * arc A j i * ρ
  let w := fun i j => Real.exp (u i) * Real.exp (v j)
  let g := fun i j => Real.log (1 + w i j + w j i + Real.exp ρ * w i j * w j i)
  have h : off (fun i j => f i j + f j i + m i j) ≤ off g := by
    unfold off
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · exact le_rfl
    next hij =>
      simpa only [f, m, g, w, arc, ite_eq_right hij, ite_eq_right (Ne.symm hij), Real.exp_add] using
        pair_nonpos (A i j) (A j i) (u i + v j) (u j + v i) ρ
  rw [offAdd,offAdd,reverse f] at h
  have hf : off f = (∑ i, (∑ j, arc A i j)*u i) + (∑ j, (∑ i, arc A i j)*v j) := by
    have hf := mainDiagonal f
    have h₀ : (∑ i, f i i) = 0 := by simp [f,arc]
    rw [h₀,add_zero] at hf
    rw [← hf]
    simp only [f,mul_add,sum_add_distrib,sum_mul]
    rw [sum_comm (f := fun i j => arc A i j*v j)]
  have hm : off m = (∑ i, ∑ j, arc A i j * arc A j i)*ρ := by
    have hm := mainDiagonal m
    have h₀ : (∑ i, m i i) = 0 := by simp [m,arc]
    rw [h₀,add_zero] at hm
    rw [← hm]
    simp only [m,sum_mul]
  rw [hm,hf] at h
  unfold fitLog likelihood
  simp only [Real.log_exp]
  dsimp only [g,w] at h
  linarith only [h]

private lemma constant_fit (A : Digraph n) (hn : 0 < n) :
    -(2 * arcCount A * Real.log n) - 1 ≤
      fitLog A (fun _ => -(2*Real.log n)) 0 0 := by
  have positive : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold fitLog
  simp only [Pi.zero_apply,Real.exp_zero]
  apply le_trans _ ((compareFit _ _ _ _ _ 1).2 (fun _ => (Real.exp_pos _).le)
    (fun _ => zero_le_one))
  unfold objective
  simp only [Real.log_exp,Real.log_one,mul_zero,sum_const_zero,add_zero,← sum_mul,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [show Real.exp (-(2*Real.log n)) = ((n:ℝ)^2)⁻¹ by
    rw [Real.exp_neg,two_mul,Real.exp_add,Real.exp_log positive,sq]]
  unfold arcCount
  apply le_of_eq
  field_simp

/-- A constant sender fit controls the gain uniformly over all observed graphs. See `eq:tiny`. -/
theorem finiteGain {n : ℕ} (A : Digraph n) (hn : 0 < n) :
    0 ≤ receiverGain A ∧ receiverGain A ≤ 4*arcCount A*Real.log n + 2 := by
  let S := Set.range (fun w : (Fin n → ℝ) × (Fin n → ℝ) × ℝ =>
    fitLog A w.1 w.2.1 w.2.2)
  let T := Set.range (fun w : (Fin n → ℝ) × ℝ => fitLog A w.1 0 w.2)
  have sub : T ⊆ S := Set.range_subset_iff.mpr fun w => ⟨(w.1,0,w.2),rfl⟩
  have hs : ∀ y ∈ S, y ≤ 0 := by
    rintro _ ⟨w,rfl⟩
    exact fitLog_nonpos A _ _ _
  have hb : BddAbove S := ⟨0,hs⟩
  have lo : -(2 * arcCount A * Real.log n) - 1 ≤ sSup T :=
    (constant_fit A hn).trans (le_csSup (hb.mono sub) ⟨(fun _ => -(2*Real.log n),0),rfl⟩)
  have up : sSup S ≤ 0 := csSup_le (Set.range_nonempty _) hs
  have nested : sSup T ≤ sSup S := csSup_le_csSup hb (Set.range_nonempty _) sub
  change 0 ≤ 2*(sSup S-sSup T) ∧ 2*(sSup S-sSup T) ≤ _
  constructor <;> linarith only [lo,up,nested]

end ReceiverTest
