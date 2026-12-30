module

public import MayerRatios.DiffPool
public import MayerRatios.Activity

@[expose] public section

namespace MayerRatios.Difference

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

lemma lost_bound {t h : ℝ} {n i J : ℕ} {a : ℕ × ℕ → ℝ} {v : ℕ → ℝ}
    (ht : 0 < t) (hh : 0 < h) (hi : n ≤ i)
    (ha : ∀ b, 0 ≤ a b) (hv : ∀ j, HasSum (term t a j) (v j))
    (cap : ∀ j, v j ≤ 1)
    (hr : ∀ j, rare t (1/16384) a j ≤ 4 * Real.exp (-(1/524288))^j)
    (step : ∀ k m : ℕ, 8*(1+t)*h*n < |drift t k m n| →
      (1+h)^J * weight t k m i ≤ weight t k m (i+J) + weight t k m (i-J)) :
    |lost t h a n i| ≤ 4 * Real.exp (-(1/524288))^n + 2 * ((1+h)^J)⁻¹ := by
  let w := ((1+h)^J)⁻¹
  have hw : 0 < w := by unfold w; positivity
  have hn := Angular.nonneg ht ha
  let E := fun b : ℕ × ℕ => if (b.2:ℝ) < 1/16384*i then term t a i b else 0
  have he (b) : 0 ≤ E b := ite_nonneg (hn i b) le_rfl
  have hE : HasSum E (rare t (1/16384) a i) := by
    refine (Summable.of_nonneg_of_le he ?_ (hv i).summable).hasSum
    intro b
    unfold E
    split
    exacts [le_rfl,hn i b]
  have hs := lost_sum ht ha hv h n i
  rw [abs_of_nonneg (hs.nonneg (fun b => ite_nonneg le_rfl (hn _ _)))]
  refine le_trans (hasSum_le ?_ hs (hE.add (((hv (i+J)).add (hv (i-J))).mul_left w))) ?_
  · intro b
    have hp := mul_nonneg hw.le (add_nonneg (hn (i+J) b) (hn (i-J) b))
    change (if central t h n b then 0 else term t a i b) ≤
      E b + w * (term t a (i+J) b + term t a (i-J) b)
    split
    · exact add_nonneg (he b) hp
    rename_i hb
    by_cases hm : (b.2:ℝ) < 1/16384*i
    · rw [show E b = term t a i b from ite_eq_left hm]
      exact le_add_of_nonneg_right hp
    have h₁ : 1/16384*(n:ℝ) ≤ b.2 := (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hi) (by norm_num : (0:ℝ) ≤ 1/16384)).trans (le_of_not_gt hm)
    have hx := step b.1 b.2 (lt_of_not_ge (fun h₂ => hb ⟨h₁,h₂⟩))
    refine le_add_of_nonneg_of_le (he b) ?_
    unfold w
    rw [le_inv_mul_iff₀ (by positivity),term,term,term,←mul_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hx (ha b)
  · have hq := Real.exp_le_one_iff.mpr (by norm_num : -(1/524288:ℝ) ≤ 0)
    refine add_le_add ((hr i).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (Real.exp_pos _).le hq hi) (by norm_num))) ?_
    rw [mul_comm w]
    exact mul_le_mul_of_nonneg_right (by linarith only [cap (i+J),cap (i-J)]) hw.le

lemma lower (d : ℕ) (hd : 0 < d) (f : Space d → ℝ) (hf : Repulsive f)
    {n : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ Real.log (n+1:ℝ)) :
    0 < (growth f)⁻¹ ^ n * rooted f n ∧
      -44*Real.log (n+1:ℝ)^2 ≤ Real.log ((growth f)⁻¹ ^ n * rooted f n) := by
  have hg : 0 < growth f := Real.exp_pos _
  have hp : 0 < rooted f n := zero_lt_one.trans_le ((growthBounds hd hf).2.2.1 n).1
  refine ⟨by positivity,?_⟩
  rw [Real.log_mul (by positivity) hp.ne',Real.log_pow,Real.log_inv]
  have h₁ : 1/3 ≤ Real.log (3/2) := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/2) using 1
    norm_num
  have h₂ : Real.log n / Real.log (3/2) ≤ 3*Real.log (n+1:ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    have hx : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    linarith only [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ Real.log (n+1:ℝ)),
      Real.log_le_log hx (le_add_of_nonneg_right zero_le_one)]
  have h₃ := mul_le_mul (by linarith only [hl,h₂] :
      1+Real.log n / Real.log (3/2) ≤ 4*Real.log (n+1:ℝ))
    (by linarith only [hl] : 6*Real.log (n+1:ℝ)+5 ≤ 11*Real.log (n+1:ℝ))
    (by linarith only [hl]) (by linarith only [hl])
  linarith only [h₃,(growthBounds hd hf).2.2.2.2 n hn]

end
end MayerRatios.Difference
