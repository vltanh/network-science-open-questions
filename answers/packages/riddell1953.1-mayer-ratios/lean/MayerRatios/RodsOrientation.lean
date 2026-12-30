module

public import MayerRatios.RodsDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped ComplexConjugate

namespace Shift

def prev (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => w j

lemma minor {m i j : ℕ} {w : ℕ → ℝ} (hw : Concave.Weights (m+1) w) (h : i < j) :
    0 ≤ prev w j * w i - prev w i * w j := by
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero =>
      simp only [prev,zero_mul,sub_zero]
      exact mul_nonneg (hw.pos j) (hw.pos _)
    | succ i =>
      exact sub_nonneg.mpr ((hw.pair i j (by omega)).trans_eq (mul_comm _ _))

lemma shifted (m n : ℕ) (w : ℕ → ℝ) (Z : ℕ → ℂ) :
    lag m w Z n = ∑ i ∈ range (m+2), (prev w i : ℂ) * Z (n+1-m-i) := by
  rw [sum_range_succ',lag]
  simp only [prev,Complex.ofReal_zero,zero_mul,add_zero]
  exact sum_congr rfl fun i _ => by rw [show n+1-m-(i+1) = n-m-i by omega]

lemma padded {m : ℕ} {w : ℕ → ℝ} (hw : Concave.Weights (m+1) w) (n : ℕ)
    (Z : ℕ → ℂ) :
    lag m w Z (n+1) = ∑ i ∈ range (m+2), (w i : ℂ) * Z (n+1-m-i) := by
  rw [sum_range_succ,hw.tail _ le_rfl]
  simp [lag]

def det (a b : ℂ) := (conj a * b).im

lemma expand (s : Finset ℕ) (p w : ℕ → ℝ) (X : ℕ → ℂ) :
    (conj (∑ i ∈ s, (p i : ℂ) * X i) * ∑ i ∈ s, (w i : ℂ) * X i).im =
      ∑ i ∈ s, ∑ j ∈ s, p j * w i * det (X j) (X i) := by
  rw [map_sum,mul_sum,Complex.im_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_mul,Complex.im_sum]
  apply sum_congr rfl
  intro j _
  simp [det,Complex.mul_im]
  ring

end Shift

open Shift

lemma paired {m i j : ℕ} {w : ℕ → ℝ} {X : ℕ → ℂ}
    (hw : Concave.Weights (m+1) w)
    (ho : ∀ i j, i ≤ j → j ≤ m+1 → 0 ≤ det (X j) (X i))
    (hi : i ≤ m+1) (hj : j ≤ m+1) :
    0 ≤ prev w j * w i * det (X j) (X i) + prev w i * w j * det (X i) (X j) := by
  have he : det (X i) (X j) = -det (X j) (X i) := by simp [det,Complex.mul_im]; ring
  rw [he]
  rcases lt_trichotomy i j with h|h|h
  · linarith only [mul_nonneg (minor hw h) (ho i j h.le hj)]
  · subst j; ring_nf; exact le_rfl
  · have hz := ho j i h.le hi
    rw [he] at hz
    linarith only [mul_nonneg (minor hw h) hz]

/-- The adjacent translates of log-concave weights preserve orientation on a window. -/
theorem orientation {m n : ℕ} {w : ℕ → ℝ} {Z : ℕ → ℂ} (hw : Concave.Weights (m+1) w)
    (ho : ∀ i j : ℕ, i ≤ j → j ≤ m+1 →
      0 ≤ (conj (Z (n+1-m-j)) * Z (n+1-m-i)).im) :
    0 ≤ (conj (lag m w Z n) * lag m w Z (n+1)).im := by
  rw [shifted m n, padded hw n, expand]
  let X (i : ℕ) := Z (n+1-m-i)
  let t (i j : ℕ) := prev w j * w i * det (X j) (X i)
  let s := range (m+2)
  have hn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (t i j + t j i) := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    exact paired (X := X) hw ho (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj))
  simp only [sum_add_distrib] at hn
  rw [sum_comm (f := fun i j => t j i)] at hn
  exact nonneg_of_mul_nonneg_right (by rw [two_mul]; exact hn) (by norm_num : (0:ℝ)<2)

end
end MayerRatios.Rods
