module

public import ReceiverTest.Entropy

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace ReceiverTest

variable {V : Type} [Fintype V]

private theorem offLe (f g : V → V → ℝ) (h : ∀ i j, i ≠ j → f i j ≤ g i j) :
    off f ≤ off g := by
  unfold off
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  · exact h i j (by assumption)

private theorem fullProduct (r t : V → ℝ) :
    (∑ i, r i)*(∑ j, t j) = off (fun i j => r i*t j) + ∑ i, r i*t i := by
  rw [← mainDiagonal]
  simp only [sum_mul, mul_sum]
  exact sum_comm

/-- At fixed factors the correction is exactly the difference of normalizers.
At unit reciprocity the Poisson criterion is a lower bound. See `thm:likelihood`. -/
theorem compareFit {V : Type} [Fintype V] (u v : V → ℝ) (M : ℝ) (r t : V → ℝ) (a : ℝ) :
    likelihood u v M r t a =
      objective u v r t + M*Real.log a + dyadGap (fun i j => r i*t j) a ∧
    ((∀ i, 0 ≤ r i) → (∀ j, 0 ≤ t j) →
      objective u v r t ≤ likelihood u v M r t 1) := by
  constructor
  · unfold likelihood objective dyadGap
    simp only [← mul_sum, ← sum_mul]
    ring
  intro hr ht
  let w := fun i j => r i * t j
  have hn (i j) : 0 ≤ w i j := mul_nonneg (hr i) (ht j)
  have le : off (fun i j => Real.log (1+w i j+w j i+1*w i j*w j i)) ≤
      off (fun i j => w i j + w j i) := by
    refine offLe _ _ fun i j _ => ?_
    have x : 0 < 1+w i j := by linarith [hn i j]
    have y : 0 < 1+w j i := by linarith [hn j i]
    rw [show 1+w i j+w j i+1*w i j*w j i = (1+w i j)*(1+w j i) by ring,
      Real.log_mul x.ne' y.ne']
    linarith [Real.log_le_sub_one_of_pos x, Real.log_le_sub_one_of_pos y]
  rw [offAdd, reverse w] at le
  unfold objective likelihood
  rw [Real.log_one, fullProduct]
  dsimp only [w] at le
  linarith [sum_nonneg (s := univ) fun i _ => mul_nonneg (hr i) (ht i)]

private theorem logs (u v r t : V → ℝ) (y : V → V → ℝ)
    (row : ∀ i, (∑ j, if i = j then 0 else y i j) = u i)
    (col : ∀ j, (∑ i, if i = j then 0 else y i j) = v j)
    (ok : ∀ i j, y i j ≠ 0 → r i ≠ 0 ∧ t j ≠ 0) :
    off (fun i j => y i j * Real.log (r i * t j)) =
      (∑ i, u i * Real.log (r i)) + (∑ j, v j * Real.log (t j)) := by
  have e : (fun i j => y i j * Real.log (r i * t j)) =
      (fun i j => y i j * Real.log (r i) + y i j * Real.log (t j)) := by
    funext i j
    by_cases h : y i j = 0
    · simp [h]
    rw [Real.log_mul (ok i j h).1 (ok i j h).2, mul_add]
  rw [e, offAdd]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [← row i, sum_mul]
    exact sum_congr rfl fun j _ => by split <;> simp
  · unfold off
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← col j, sum_mul]
    exact sum_congr rfl fun i _ => by split <;> simp

/-- For any feasible corrected margins and mutual mass, the entropy bound
holds simultaneously for all positive choices of fitted parameters. See `thm:likelihood`. -/
theorem likelihoodUpper {V : Type} [Fintype V]
    (u v R S : V → ℝ) (H : V → V → ℝ) (b M : ℝ)
    (hr : ∀ i, 0 ≤ R i) (hs : ∀ i, 0 ≤ S i) (hh : ∀ i j, 0 ≤ H i j)
    (hb : 0 ≤ b)
    (r t : V → ℝ) (a : ℝ) (hp : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i) (ha : 0 < a) :
    let z := fun i j => R i*S j
    let y := fun i j => z i j * H i j
    (∀ i, (∑ j, if i = j then 0 else y i j) = u i) →
    (∀ j, (∑ i, if i = j then 0 else y i j) = v j) →
    off (fun i j => b*y i j*y j i)/2 = M →
    (∀ i j, i ≠ j → y i j + y j i ≤ 1/2) →
    (∀ i j, i ≠ j → b*y i j ≤ 1) →
    likelihood u v M r t a ≤ objective u v R S + (∑ i, z i i) +
      off (fun i j => penalty (z i j) (z j i) (H i j) (H j i) b)/2 := by
  intro z y row col hmass small cap
  let f := fun i j => y i j * Real.log (r i*t j)
  let g := fun i j => Real.log (1+r i*t j+r j*t i+a*(r i*t j)*(r j*t i))
  let l := fun i j => y i j * Real.log (z i j)
  let m := fun i j => b*y i j*y j i
  let E := fun i j => penalty (z i j) (z j i) (H i j) (H j i) b
  have ub : off (fun i j => f i j + f j i + m i j * Real.log a - g i j) ≤
      off (fun i j => l i j + l j i - z i j - z j i + E i j) := by
    refine offLe _ _ fun i j h => ?_
    exact entropy _ _ _ _ b (r i*t j) (r j*t i) a
      (mul_nonneg (hr i) (hs j)) (mul_nonneg (hr j) (hs i)) (hh i j) (hh j i)
      hb (small i j h) (cap i j h) (cap j i h.symm) (mul_pos (hp i) (ht j))
      (mul_pos (hp j) (ht i)) ha
  rw [offSub, offAdd, offAdd, reverse f, offAdd, offSub, offSub, offAdd,
    reverse l, reverse z] at ub
  have fl : off f = (∑ i, u i * Real.log (r i)) + (∑ j, v j * Real.log (t j)) :=
    logs u v r t y row col fun i j _ => ⟨(hp i).ne', (ht j).ne'⟩
  have ll : off l = (∑ i, u i * Real.log (R i)) + (∑ j, v j * Real.log (S j)) := by
    apply logs u v R S y row col
    intro i j h
    exact mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1
  have mm : off (fun i j => m i j * Real.log a) = 2*M*Real.log a := by
    have hm : off m = 2*M := by change off m / 2 = M at hmass; linarith
    rw [← hm]
    simp only [off, sum_mul, ite_mul, zero_mul]
  rw [fl,ll,mm] at ub
  unfold likelihood objective
  rw [fullProduct]
  dsimp only [E, z, g] at *
  linarith only [ub]

end ReceiverTest
