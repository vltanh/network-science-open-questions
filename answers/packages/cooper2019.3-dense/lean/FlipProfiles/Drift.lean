module

public import FlipProfiles.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace FlipProfiles

/-- Cut growth at the hub, `lem:cut`. -/
theorem cut (a b c w : Bool) :
    cross a c + cross b w ≤ cross a b + cross c w + 2 * cross b c := by
  cases a <;> cases b <;> cases c <;> cases w <;> decide

/-- Second moment bound for thinned survivors, `lem:thinning`. -/
theorem thinning (m v : ℕ → ℝ) (q : ℝ) (hq : 1/2 ≤ q) (hu : q ≤ 1)
    (hv : v 0 = 0) (hm : ∀ i, 0 ≤ m i) (hs : ∀ i, m (i+1) = q*m i)
    (hb : ∀ i, v (i+1) ≤ q^2*v i + 2*(1-q)*m i) (i : ℕ) :
    v i ≤ 4*m i := by
  induction i with
  | zero => rw [hv]; exact mul_nonneg (by norm_num) (hm 0)
  | succ i ih =>
    apply (hb i).trans
    rw [hs]
    have h := mul_le_mul_of_nonneg_left ih (sq_nonneg q)
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hu)
      (mul_nonneg (show 0 ≤ 4*q-2 by linarith) (hm i))]

/-- Sum of complementary increments at a pivot, `lem:pivot`. -/
theorem pivot {V : Type} (P Q : Finset V) (f : V → ℝ) (b c l : ℝ)
    (hc : P.card = Q.card) (hs : (∑ i ∈ P, f i) - (∑ i ∈ Q, f i) = l*(c-b)) :
    (∑ i ∈ P, ∑ j ∈ Q, change (f i) b c (f j)) =
      -2*(P.card:ℝ)*l*(b-c)^2 := by
  simp only [change, ← sum_mul, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hc]
  linear_combination 2*(Q.card:ℝ)*(b-c)*hs

/-- Quadratic energy on an eigenvector, `lem:energy`. -/
theorem energy {V : Type} [Fintype V] (G : V → V → ℝ) (u : V → ℝ) (d m : ℝ)
    (hs : ∀ i j, G i j = G j i) (hd : ∀ i, ∑ j, G i j = d)
    (hu : ∀ i, ∑ j, G i j*u j = m*u i) (hn : ∑ i, (u i)^2 = 1) :
    (∑ i, ∑ j, G i j*(u i-u j)^2) = 2*(d-m) := by
  have row : (∑ i, ∑ j, G i j*(u i)^2) = d := by
    simp only [← sum_mul, hd, ← mul_sum, hn, mul_one]
  have col : (∑ i, ∑ j, G i j*(u j)^2) = d := by
    rw [sum_comm]
    simpa only [hs] using row
  have pair : (∑ i, ∑ j, 2*u i*(G i j*u j)) = 2*m := by
    simp only [← mul_sum, hu]
    rw [← mul_one (2*m), ← hn, mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  have sub (i j : V) :
      G i j*(u i-u j)^2 = G i j*(u i)^2 + G i j*(u j)^2 - 2*u i*(G i j*u j) := by ring
  simp only [sub, sum_sub_distrib, sum_add_distrib, row, col, pair]
  ring

/-- Increment from a unit vector, `lem:increment`. -/
theorem increment (a b c w : ℝ) (h : a^2+b^2+c^2+w^2 ≤ 1) :
    (change a b c w)^2 ≤ 4*(a^2+b^2+c^2+w^2) := by
  have s : 0 ≤ a^2+b^2+c^2+w^2 := by positivity
  have e : (a-w)^2 + (b-c)^2 ≤ 2*(a^2+b^2+c^2+w^2) := by
    nlinarith [sq_nonneg (a+w), sq_nonneg (b+c)]
  have r : ((a-w)^2 + (b-c)^2)^2 ≤ (2*(a^2+b^2+c^2+w^2))^2 := by
    gcongr
  unfold change
  nlinarith only [r, sq_nonneg ((a-w)^2-(b-c)^2), mul_le_of_le_one_right s h]

/-- Drift under an increasing transform, `lem:transform`. -/
theorem transform (a x y : ℝ) (ha : 4 ≤ a) (hx : 0 ≤ x) (hy : -2 ≤ y) :
    (a/(a+x))^2*y - 2/a*y^2 ≤ scale a (x+y) - scale a x ∧
      |scale a (x+y) - scale a x| ≤ 2*|y| := by
  have ha' : 0 < a := by linarith
  have h₁ : 0 < a+x := by linarith
  have h₂ : 0 < a+x+y := by linarith
  have id : scale a (x+y) - scale a x = a^2*y/((a+x)*(a+x+y)) := by
    unfold scale
    rw [← add_assoc]
    field_simp
    ring
  rw [id]
  constructor
  · have haux : (a/(a+x))^2 / (a+x+y) ≤ 2/a := by
      calc
        _ ≤ 1 / (a+x+y) := by
          gcongr
          exact pow_le_one₀ (by positivity) ((div_le_one h₁).mpr (by linarith))
        _ ≤ 2/a := by
          rw [div_le_div_iff₀ h₂ ha']
          linarith
    calc
      _ ≤ (a/(a+x))^2*y - ((a/(a+x))^2 / (a+x+y))*y^2 := by
        gcongr
      _ = _ := by field_simp; ring
  · rw [abs_div, abs_mul, abs_of_pos (show 0 < a^2 by positivity),
      abs_of_pos (show 0 < (a+x)*(a+x+y) by positivity), div_le_iff₀ (by positivity)]
    have r : a^2 ≤ 2*((a+x)*(a+x+y)) := by
      nlinarith only [mul_le_mul_of_nonneg_left (show a ≤ 2*(a+x+y) by linarith)
        h₁.le, mul_nonneg ha'.le hx]
    nlinarith only [mul_le_mul_of_nonneg_right r (abs_nonneg y)]

end FlipProfiles
