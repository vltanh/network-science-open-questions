module

public import Broom.RootBounds

@[expose] public section
open Finset
noncomputable section

namespace Broom

private def ratioRate (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (pathRatio a (j+1))^2 * (1 + ratioRate a j)

private def massRate (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => ratioRate a (j+1) * (1 + pathMass a j) + pathRatio a (j+1)*massRate a j

private lemma ratioLine {x a : ℝ} (hx : 2 ≤ x) (ha : 2 ≤ a) (j : ℕ) :
    pathRatio a j + ratioRate a j * (a-x) ≤ pathRatio x j := by
  induction j with
  | zero => simp [ratioRate, pathRatio]
  | succ j ih =>
    have z := ratioDenom hx j
    let r := pathRatio a (j+1)
    have b : 2*r - r^2*(x-pathRatio x j) ≤ pathRatio x (j+1) := by
      rw [pathRatio, le_div_iff₀ z]
      linarith [sq_nonneg (1-r*(x-pathRatio x j))]
    have t : r^2*(a-pathRatio a j) = r := by
      rw [sq, mul_assoc, show r * (a-pathRatio a j) = 1 from ratioStep ha j, mul_one]
    rw [ratioRate]
    change r + r^2 * (1+ratioRate a j) * (a-x) ≤ _
    linarith [mul_le_mul_of_nonneg_left ih (sq_nonneg r)]

private lemma productLine {u v da db a b t : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (hu : a + da*t ≤ u) (hv : b + db*t ≤ v) (h : 0 ≤ (u-a)*(v-b)) :
    a*b + (da*b + a*db)*t ≤ u*v := by
  linarith [mul_le_mul_of_nonneg_left hu pb, mul_le_mul_of_nonneg_left hv pa]

private lemma sameDirection {x a : ℝ} (hx : 2 ≤ x) (ha : 2 ≤ a) (i j : ℕ) :
    0 ≤ (pathRatio x i - pathRatio a i) * (pathMass x j - pathMass a j) := by
  rcases le_total x a with h|h
  · exact mul_nonneg (sub_nonneg.mpr ((pathAntitone i).1 hx ha h))
      (sub_nonneg.mpr ((pathAntitone j).2.1 hx ha h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((pathAntitone i).1 ha hx h))
      (sub_nonpos.mpr ((pathAntitone j).2.1 ha hx h))

private lemma massLine {x a : ℝ} (hx : 2 ≤ x) (ha : 2 ≤ a) (j : ℕ) :
    pathMass a j + massRate a j * (a-x) ≤ pathMass x j := by
  induction j with
  | zero => simp [massRate, pathMass]
  | succ j ih =>
    rw [pathMass, massRate, pathMass]
    exact productLine (ratioBounds ha _).1 (add_nonneg zero_le_one (massNonneg ha j))
      (ratioLine hx ha _) (by linarith)
      (by simpa using sameDirection hx ha (j+1) j)

private lemma costLine {x a : ℝ} (hx : 2 ≤ x) (ha : 2 ≤ a) (i j : ℕ) :
    1+a+pathRatio a i * pathMass a j +
      (1-(ratioRate a i*pathMass a j + pathRatio a i*massRate a j)) * (x-a) ≤
      1+x+pathRatio x i * pathMass x j := by
  have l := productLine (ratioBounds ha i).1 (massNonneg ha j)
    (ratioLine hx ha i) (massLine hx ha j) (sameDirection hx ha i j)
  linarith

lemma smallLines {x : ℝ} (hx : 2 ≤ x) (hu : x ≤ 9/4) :
    331/100 < 1+x+pathRatio x 2 * pathMass x 1 ∧
    18/5 < 1+x+pathRatio x 2 * pathMass x 2 ∧
    383/100 < 1+x+pathRatio x 2 * pathMass x 3 ∧
    4 < 1+x+pathRatio x 2 * pathMass x 5 := by
  have t := costLine hx (show (2 : ℝ) ≤ 9/4 by norm_num) 2
  have a := t 1
  have b := t 2
  have c := t 3
  have d := t 5
  norm_num [ratioRate, massRate, pathRatio, pathMass] at a b c d ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma shortLines {x : ℝ} (hx : Real.sqrt 5 ≤ x) :
    69/20 < pathCost 2 x ∧ 1823/500 < pathCost 3 x := by
  have h : 223/100 ≤ x := by
    apply le_trans _ hx
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have t := costLine (cutoff.le.trans hx) (show (2 : ℝ) ≤ 223/100 by norm_num)
  have a := t 2 1
  have b := t 3 2
  rw [pathCost, pathCost, deepSucc, deepSucc]
  norm_num [ratioRate, massRate, pathRatio, pathMass] at a b ⊢
  exact ⟨by linarith, by linarith⟩

end Broom
