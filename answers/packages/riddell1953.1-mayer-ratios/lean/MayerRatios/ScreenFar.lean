module

public import MayerRatios.ScreenCompare
public import MayerRatios.TranslateLoss

@[expose] public section

namespace MayerRatios.Away

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {x y k ε : ℝ}

lemma escape_multiple (hf : Repulsive f) (b : Space d) (n : ℕ) (m : ℕ) :
    escape f ((m+1) • b) n ≤ (m+1:ℝ) * escape f b n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul]
    push_cast
    refine le_trans (escape_add hf _ _ n) ?_
    linarith

lemma escape_scaled (hd : 0 < d) (hf : Repulsive f) (b : Space d) (m : ℕ)
    (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    stepSeries (escape f ((m+1) • b)) x ≤ (m+1:ℝ) * stepSeries (escape f b) x := by
  have hs : Short f := escape_bound hf
  refine hasSum_le ?_ (escape_has hd hf hs _ hx hr).1.hasSum
    ((escape_has hd hf hs b hx hr).1.hasSum.mul_left _)
  intro n
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (escape_multiple hf b n m) (pow_nonneg hx _)

private lemma split_point {M : ℝ} (hM : 16 ≤ M) (hε : 0 < ε) (b : Space d)
    (hb : ‖b‖ ≤ ε * (M/16)) :
    ∃ m : ℕ, ∃ a : Space d, ‖a‖ < ε ∧ b = (m+1) • a ∧ 2 * (m+1:ℝ) ≤ M / 4 := by
  let m := ⌊M/16⌋₊
  have hm : M/16 < (m+1:ℝ) := Nat.lt_floor_add_one _
  have hu : (m:ℝ) ≤ M/16 := Nat.floor_le (by linarith)
  refine ⟨m,((m:ℝ)+1)⁻¹ • b,?_,?_,by linarith⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ (by positivity)]
    exact hb.trans_lt (by rw [mul_comm ε]; exact mul_lt_mul_of_pos_right hm hε)
  · rw [← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_add,Nat.cast_one,smul_inv_smul₀ (by positivity)]

lemma far_rate (hd : 0 < d) (hf : Repulsive f)
    (hk : 0 < k) (hε : 0 < ε) (hit : ∀ b : Space d, ‖b‖ < ε → k ≤ overlap f b)
    (hx : (growth f)⁻¹ / 2 ≤ x) (hxy : x ≤ y) (hy : y < (growth f)⁻¹)
    (hdouble : stepSeries (rooted f) x = stepSeries (rooted f) y / 2)
    (hM : 16 ≤ k*(growth f)⁻¹*stepSeries (rooted f) y)
    (b : Space d) (hb : ‖b‖ ≤ ε * (k*(growth f)⁻¹*stepSeries (rooted f) y / 16))
    (t : ℝ) (ht : t ∈ Set.Icc x y) :
    2 * stepSeries (escape f b) t ≤ stepSeries (plain f) t := by
  have hg : 0 < growth f := Real.exp_pos _
  have hs : Short f := escape_bound hf
  have hx₀ : 0 ≤ x := le_trans (by positivity) hx
  have ht₀ := hx₀.trans ht.1
  have ht₁ := ht.2.trans_lt hy
  obtain ⟨m,a,ha,rfl,hm⟩ := split_point hM hε b hb
  have hu := (rooted_has hd hf ht₀ ht₁).2
  have hux := root_mono hd hf hx₀ ht.1 ht₁
  rw [hdouble] at hux
  have bound : 2 * (m+1:ℝ) ≤ overlap f a * (t * stepSeries (rooted f) t) := by
    refine hm.trans ?_
    have hh := (rooted_has hd hf (hx₀.trans hxy) hy).2
    calc
      _ = k * ((growth f)⁻¹ / 2 * (stepSeries (rooted f) y / 2)) := by ring
      _ ≤ _ := mul_le_mul (hit _ ha)
        (mul_le_mul (hx.trans ht.1) hux (by positivity) ht₀)
        (by positivity) (hk.le.trans (hit _ ha))
  refine le_trans (mul_le_mul_of_nonneg_left (escape_scaled hd hf a m ht₀ ht₁)
    (by norm_num)) ?_
  rw [←mul_assoc,mul_comm (2 * _)]
  exact (mul_le_mul_of_nonneg_left bound (escape_has hd hf hs a ht₀ ht₁).2).trans
    (escape_local hd hf hs a ht₀ ht₁)

end
end MayerRatios.Away
