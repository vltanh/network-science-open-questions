module

public import ReceiverTest.Calibration

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace ReceiverTest

/-- The rational lower bound on the logarithm used in the kernel and entropy estimates. See `lem:kernel`. -/
theorem logDifference (x : ℝ) (hx : 0 < x) (hu : x < 1) :
    2*x/(2-x) < -Real.log (1-x) := by
  let f (t : ℝ) := -Real.log (1-t) - 2*t/(2-t)
  let g (t : ℝ) := t^2 / ((1-t)*(2-t)^2)
  have h (t : ℝ) (ht : t < 1) : HasDerivAt f (g t) t := by
    have a : 0 < 1-t := by linarith
    have b : 0 < 2-t := by linarith
    convert (((((hasDerivAt_id' t).const_sub 1).log a.ne').neg).sub
      (((hasDerivAt_id' t).const_mul 2).div ((hasDerivAt_id' t).const_sub 2) b.ne')) using 1
    unfold g
    field_simp
    ring
  have sm : StrictMonoOn f (Set.Icc 0 x) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) ?_ (f' := g) ?_ ?_
    · intro t ht
      have lt := (Set.mem_Icc.mp ht).2.trans_lt hu
      exact (h t lt).continuousAt.continuousWithinAt
    · intro t ht
      exact (h t ((Set.mem_Icc.mp (interior_subset ht)).2.trans_lt hu)).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have hl := (Set.mem_Ioo.mp ht).1
      have a : 0 < 1-t := by linarith [(Set.mem_Ioo.mp ht).2]
      have b : 0 < 2-t := by linarith
      unfold g
      positivity
  have H := sm (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx
  simpa [f, sub_pos] using H

/-- The logarithmic lower bound gives the strict sign change of the kernel. See `lem:kernel`. -/
theorem strictKernel (t : ℝ) (ht : 0 < t) :
    (t < 2 → 1/2 < crossing t) ∧ (2 < t → crossing t < 1/2) := by
  exact kernel t ht (logDifference t ht)

/-- The alternating quadratic and cubic bounds hold on the entire positive ray. See `lem:correction`. -/
theorem logBracket (x : ℝ) (hx : 0 ≤ x) :
    x - x^2/2 ≤ Real.log (1+x) ∧ Real.log (1+x) ≤ x - x^2/2 + x^3/3 := by
  let f (t : ℝ) := Real.log (1+t) - (t - t^2/2)
  let g (t : ℝ) := t^3/3 - f t
  have hf (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (t^2/(1+t)) t := by
    have h : 0 < 1+t := by linarith
    convert (((hasDerivAt_id' t).const_add 1).log h.ne').sub
      ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2)) using 1
    dsimp
    field_simp
    ring
  have hg (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g (t^3/(1+t)) t := by
    have h : 0 < 1+t := by linarith
    convert ((((hasDerivAt_id' t).pow 3).div_const 3).sub (hf t ht)) using 1
    dsimp
    field_simp
    ring
  have gain (w : ℝ → ℝ) (k : ℕ) (hw : ∀ t, 0 ≤ t → HasDerivAt w (t^k/(1+t)) t) :
      w 0 ≤ w x := by
    have h : MonotoneOn w (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) ?_
        (f' := fun t => t^k/(1+t)) ?_ ?_
      · exact fun t ht => (hw t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hw t (interior_subset ht)).hasDerivWithinAt
      · intro t ht
        have : 0 ≤ t := interior_subset ht
        positivity
    exact h (Set.mem_Ici.mpr le_rfl) hx hx
  have hlo := gain f 2 hf
  have hhi := gain g 3 hg
  simp [f,g] at hlo hhi
  constructor <;> linarith

private theorem pairError (x y a δ : ℝ) (hx : 0 ≤ x ∧ x ≤ δ) (hy : 0 ≤ y ∧ y ≤ δ)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hd : 0 ≤ δ) (hh : δ ≤ 1/2) :
    |x + y - Real.log (1 + x + y + a*x*y) - (x^2+y^2)/2 - (1-a)*x*y| ≤
      12 * δ * (x^2+y^2) := by
  let t := x+y
  let v := a*x*y
  let z := t+v
  have h0 : 0 ≤ t := add_nonneg hx.1 hy.1
  have h1 : 0 ≤ v := mul_nonneg (mul_nonneg ha hx.1) hy.1
  have h2 : v ≤ x*y := by unfold v; nlinarith [mul_nonneg hx.1 hy.1]
  have h3 : t ≤ 1 := by unfold t; linarith [hx.2,hy.2]
  have h4 : v ≤ t^2 := by unfold t; nlinarith
  have h5 : 0 ≤ z := add_nonneg h0 h1
  have h6 : z ≤ 2*t := by unfold z; nlinarith
  have err := logBracket z h5
  have size : t^3 ≤ 4 * δ * (x^2+y^2) := by
    have sm : t ≤ 2*δ := by unfold t; linarith [hx.2,hy.2]
    have sq : t^2 ≤ 2*(x^2+y^2) := by unfold t; nlinarith [sq_nonneg (x-y)]
    nlinarith [mul_le_mul sm sq (sq_nonneg t) (by positivity)]
  have diff : z^2-t^2 ≤ 3*t^3 := by
    have : z-t = v := by unfold z; ring
    nlinarith [mul_le_mul (show z-t ≤ t^2 by linarith) (show z+t ≤ 3*t by linarith)
      (add_nonneg h5 h0) (sq_nonneg t)]
  have eq : x + y - Real.log (1 + x + y + a*x*y) - (x^2+y^2)/2 - (1-a)*x*y =
      z - Real.log (1+z) - t^2/2 := by
    unfold z v t
    rw [show 1+x+y+a*x*y = 1+(x+y+a*x*y) by ring]
    ring
  rw [eq, abs_le]
  have cube : z^3 ≤ (2*t)^3 := by gcongr
  have sq : t^2 ≤ z^2 := by have : t ≤ z := le_add_of_nonneg_right h1; gcongr
  constructor <;> nlinarith [err.1, err.2, pow_nonneg h0 3]

variable {V : Type} [Fintype V]

/-- Swapping the endpoints preserves the sum over distinct ordered pairs. -/
theorem reverse (f : V → V → ℝ) : off (fun i j => f j i) = off f := by
  unfold off
  rw [sum_comm]
  simp_rw [@eq_comm V _ _]

/-- The omitted diagonal accounts for the difference from the full square. -/
theorem mainDiagonal (w : V → V → ℝ) :
    (∑ i, ∑ j, w i j) = off w + ∑ i, w i i := by
  unfold off
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : (∑ j, if i = j then w i j else 0) = w i i := by simp
  conv_rhs => rhs; rw [← h]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split <;> simp

/-- Addition under the sum over distinct ordered pairs. -/
theorem offAdd (f g : V → V → ℝ) :
    off (fun i j => f i j + g i j) = off f + off g := by
  unfold off
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split <;> simp

/-- Subtraction under the sum over distinct ordered pairs. -/
theorem offSub (f g : V → V → ℝ) :
    off (fun i j => f i j - g i j) = off f - off g := by
  unfold off
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by split <;> simp

private theorem offScale (a : ℝ) (f : V → V → ℝ) :
    off (fun i j => a * f i j) = a * off f := by
  simp [off, mul_sum]

/-- Second order comparison of the loopless dyad log partition with the full
Poisson square, uniformly for trial reciprocity factors up to one. See `lem:correction`. -/
theorem correction {V : Type} [Fintype V] (w : V → V → ℝ) (a δ : ℝ)
    (ha : 0 ≤ a) (hua : a ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ δ) :
    |dyadGap w a - (∑ i, w i i) - off (fun i j => w i j ^ 2)/2 -
        (1-a) * off (fun i j => w i j * w j i) / 2| ≤
      12 * δ * off (fun i j => w i j ^ 2) := by
  let f := fun i j => Real.log (1+w i j+w j i+a*w i j*w j i)
  let S := fun i j => w i j ^ 2
  let T := fun i j => w i j * w j i
  let E := fun i j => w i j + w j i - f i j -
    (1/2)*(S i j + S j i) - (1-a)*T i j
  have e : |off E| ≤ off (fun i j => (12*δ)*(S i j + S j i)) := by
    unfold off
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    by_cases eq : i = j
    · simp [eq]
    simp only [ite_eq_right eq]
    have h := pairError (w i j) (w j i) a δ (hw i j) (hw j i) ha hua hδ hδ'
    dsimp only [E, S, f, T]
    rw [one_div, inv_mul_eq_div, ← mul_assoc (1-a)]
    exact h
  have q : off E = 2 * (dyadGap w a - (∑ i, w i i) - off S / 2 - (1-a) * off T / 2) := by
    dsimp only [E]
    rw [offSub, offSub, offSub, offScale, offScale, offAdd, offAdd,
      reverse w, reverse S]
    change _ = 2*((∑ i, ∑ j, w i j) - off f / 2 - _ - _ - _)
    rw [mainDiagonal]
    ring
  rw [q, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), offScale, offAdd, reverse S] at e
  change |dyadGap w a - (∑ i, w i i) - off S / 2 - (1-a) * off T / 2| ≤ 12*δ*off S
  linarith

end ReceiverTest
