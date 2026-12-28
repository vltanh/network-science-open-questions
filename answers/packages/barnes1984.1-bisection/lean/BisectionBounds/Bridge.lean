module

public import BisectionBounds.Geometry

@[expose] public section
open Finset
noncomputable section

namespace BisectionBounds

private def side (a : ℕ) : Vec := fun i => if i < a then 0 else 1

private lemma onSide (a b : ℕ) (x : Vec) :
    inn (a + b) (side a) x = ∑ j ∈ Ico a (a + b), x j := by
  unfold inn
  rw [← sum_range_add_sum_Ico _ (Nat.le_add_right a b)]
  have h : ∑ j ∈ range a, side a j * x j = 0 :=
    sum_eq_zero fun j hj => by simp [side, mem_range.mp hj]
  rw [h, zero_add]
  exact sum_congr rfl fun j hj => by simp [side, not_lt.mpr (mem_Ico.mp hj).1]

private lemma sideSize (a b : ℕ) : len (a + b) (side a) = b := by
  have h : len (a + b) (side a) = inn (a + b) (side a) 1 := by
    unfold len inn
    apply sum_congr rfl
    intro i _
    unfold side
    split <;> simp
  rw [h, onSide]
  simp

private def shift (a b : ℕ) (D : ℝ) : Vec := fun i => D - b * side a i

private lemma diagShift (a b : ℕ) (D : ℝ) (x : Vec) :
    diagonal (a + b) (shift a b D) x =
      D * len (a + b) x - b * ∑ j ∈ Ico a (a + b), x j ^ 2 := by
  have h := onSide a b (fun i => x i ^ 2)
  unfold diagonal shift len
  rw [← h]
  unfold inn
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

private lemma bridgeEstimate (a b : ℕ) (D : ℝ) (x : Vec) (hx : len (a + b) x = 1) :
    D - (inn (a + b) (side a) x) ^ 2 ≤
    bridgeEnergy a b x + diagonal (a + b) (shift a b D) x := by
  have h : 0 ≤ clique (range a) x := by
    unfold clique
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  unfold bridgeEnergy
  rw [diagShift, hx, onSide, cliqueIdentity (Ico a (a + b))]
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left]
  linarith [sq_nonneg (x 0 - x a)]

/-- An explicit diagonal raises the smaller clique to the large clique's second level. See `thm:bridge`. -/
theorem bridgeFloor (a b : ℕ) (B : ℝ) (ha : 0 < a) (hb : a ≤ b)
    (h : AbovePair (a + b) (bridgeEnergy a b) B) :
    (b : ℝ) * (b - a : ℝ) ≤ 4 * B := by
  let D := (b : ℝ) ^ 2 / (a + b : ℝ)
  have hb' : (0 : ℝ) < b := by exact_mod_cast ha.trans_le hb
  have hD : D * (a + b : ℝ) = b ^ 2 :=
    div_mul_cancel₀ _ (add_pos_of_nonneg_of_pos (by positivity) hb').ne'
  have htrace : ∑ j ∈ range (a + b), shift a b D j = 0 := by
    have h := onSide a b 1
    simp [inn] at h
    unfold shift
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_range, ← mul_sum, h]
    push_cast
    linarith
  have hp (x y : Vec) (hx : len (a + b) x = 1) (hy : len (a + b) y = 1)
      (hxy : inn (a + b) x y = 0) :
      2 * D - b ≤ bridgeEnergy a b x + diagonal (a + b) (shift a b D) x +
        (bridgeEnergy a b y + diagonal (a + b) (shift a b D) y) := by
    have hs := bessel (a + b) x y (side a) 1 (by norm_num) hx hy hxy
    rw [sideSize] at hs
    linarith [bridgeEstimate a b D x hx, bridgeEstimate a b D y hy]
  have hbound := h _ _ htrace hp
  push_cast at hbound
  linarith

end BisectionBounds
