module

public import MayerRatios.DiffDefs

@[expose] public section

namespace MayerRatios.Difference

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

private lemma step_right {k m s : ℕ} {t h : ℝ} (ht : 0 < t) (hh : 0 < h)
    (hd : h*((s:ℝ)+1) ≤ drift t k m s - 1) :
    (1+h) * weight t k m s ≤ weight t k m (s+1) := by
  rcases (weight_nonneg ht.le k m s).eq_or_lt with h₀|hp
  · rw [← h₀,mul_zero]
    exact weight_nonneg ht.le _ _ _
  have hk : (k:ℝ) ≤ s := by exact_mod_cast (weight_support hp).1
  have hc : (1+h)*((s:ℝ)+1-k) ≤ t*((k:ℝ)+m-s) := by
    unfold drift at hd
    linarith only [hd,mul_nonneg hh.le (Nat.cast_nonneg (α := ℝ) k)]
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)+1-k by linarith only [hk])
  rw [weight_step]
  linarith only [mul_le_mul_of_nonneg_right hc hp.le]

private lemma step_left {k m s : ℕ} {t h : ℝ} (ht : 0 < t) (hh : 0 < h)
    (hd : h*((s:ℝ)+1) ≤ 1 - drift t k m s) :
    (1+h) * weight t k m (s+1) ≤ weight t k m s := by
  rcases (weight_nonneg ht.le k m (s+1)).eq_or_lt with h₀|hp
  · rw [← h₀,mul_zero]
    exact weight_nonneg ht.le _ _ _
  have hk : (s:ℝ)+1 ≤ k+m := by exact_mod_cast (weight_support hp).2
  unfold drift at hd
  have hg : t*((k:ℝ)+m-s) ≤ (s:ℝ)+1 := by
    linarith only [hd,Nat.cast_nonneg (α := ℝ) k,show 0 ≤ h*((s:ℝ)+1) by positivity]
  have hc : (1+h)*(t*((k:ℝ)+m-s)) ≤ (s:ℝ)+1-k := by
    linarith only [hd,mul_le_mul_of_nonneg_left hg hh.le]
  apply le_of_mul_le_mul_left _ (mul_pos ht (show 0 < (k:ℝ)+m-s by linarith only [hk]))
  rw [← weight_step]
  linarith only [mul_le_mul_of_nonneg_right hc hp.le]

/-- A noncentral term with many free labels grows geometrically in one direction. -/
theorem offsets {t h : ℝ} (ht : 1 ≤ t) (hh : 0 < h) (hu : h ≤ 1/524288)
    {k m n J i l : ℕ} (hl : (l:ℝ) ≤ h*n) (hj : (J:ℝ) ≤ h*n) (hJ : J ≤ n)
    (hn : 1 ≤ h^2*n) (hi : n ≤ i) (hi' : i ≤ n+l)
    (hb : 8*(1+t)*h*n < |drift t k m n|) :
    (1+h)^J * weight t k m i ≤ weight t k m (i+J) + weight t k m (i-J) := by
  have ht₀ := zero_lt_one.trans_le ht
  have hu₁ : h ≤ 1 := by linarith only [hu]
  have hn₁ := mul_le_mul_of_nonneg_right (sq_le hh.le hu₁) (Nat.cast_nonneg (α := ℝ) n)
  have ht₁ : 0 ≤ 1+t := by positivity
  have hi₁ : (i:ℝ) ≤ n+l := by exact_mod_cast hi'
  have hi₂ : (n:ℝ) ≤ i := by exact_mod_cast hi
  have margin (s : ℕ) (hs : (s:ℝ) ≤ n + 2*h*n) :
      h*((s:ℝ)+1) + 1 ≤ 6*(1+t)*h*n := by
    linarith only [mul_le_mul_of_nonneg_left hs hh.le,hu₁,hn₁,hn,
      show 0 ≤ t*h*(n:ℝ) by positivity]
  rcases lt_abs.mp hb with hd|hd
  · refine le_add_of_le_of_nonneg ?_ (weight_nonneg ht₀.le _ _ _)
    clear hJ
    induction J with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_add_one] at hj
      have hj' := ih (by linarith only [hj])
      have hs : (↑(i+j):ℝ) ≤ n + 2*h*n := by
        rw [Nat.cast_add]
        linarith only [hi₁,hl,hj]
      rw [pow_succ',mul_assoc,Nat.add_succ]
      refine (mul_le_mul_of_nonneg_left hj' (by positivity)).trans (step_right ht₀ hh ?_)
      unfold drift at hd ⊢
      linarith only [hd,margin _ hs,mul_le_mul_of_nonneg_left hs ht₁]
  · refine le_add_of_nonneg_of_le (weight_nonneg ht₀.le _ _ _) ?_
    induction J with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_add_one] at hj
      have hj' := ih (by linarith only [hj]) (by omega)
      have hs : (↑(i-(j+1)):ℝ) ≤ n + 2*h*n := by
        rw [Nat.cast_sub (show j+1 ≤ i by omega),Nat.cast_add_one]
        linarith only [hi₁,hl,Nat.cast_nonneg (α := ℝ) j,show 0 ≤ h*(n:ℝ) by positivity]
      have hs' : (n:ℝ) - 2*h*n ≤ ↑(i-(j+1)) := by
        rw [Nat.cast_sub (show j+1 ≤ i by omega),Nat.cast_add_one]
        linarith only [hi₂,hj,show 0 ≤ h*(n:ℝ) by positivity]
      rw [pow_succ',mul_assoc]
      refine (mul_le_mul_of_nonneg_left hj' (by positivity)).trans ?_
      rw [show i-j = i-(j+1)+1 by omega]
      apply step_left ht₀ hh
      unfold drift at hd ⊢
      linarith only [hd,margin _ hs,mul_le_mul_of_nonneg_left hs' ht₁]

end
end MayerRatios.Difference
