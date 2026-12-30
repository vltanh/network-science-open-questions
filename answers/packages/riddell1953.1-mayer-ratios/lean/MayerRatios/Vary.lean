module

public import MayerRatios.Pivot
public import MayerRatios.Screen

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f g h : Space d → ℝ}

lemma blend_repulsive (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : Repulsive (blend f g t) := by
  have lo (x) : f x ≤ blend f g t x :=
    le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr (hfg x)))
  have hi (x) : blend f g t x ≤ g x := by
    have h := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr (hfg x))
    unfold blend
    linarith
  have hm : Measurable (blend f g t) := hf.meas.add ((hg.meas.sub hf.meas).const_mul _)
  have hint : Integrable (blend f g t) volume :=
    hf.integrable.add ((hg.integrable.sub hf.integrable).const_mul _)
  exact ⟨hm,hint,fun x => (hf.nonneg x).trans (lo x),
    fun x => (hi x).trans (hg.le_one x),fun x => by simp only [blend,hf.even,hg.even],
    hf.pos.trans_le (integral_mono hf.integrable hint lo)⟩

lemma blend_zero (f g : Space d → ℝ) : blend f g 0 = f := by ext; simp [blend]
lemma blend_one (f g : Space d → ℝ) : blend f g 1 = g := by ext; simp [blend]

lemma mass_inc (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g) :
    0 ≤ mass g - mass f :=
  sub_nonneg.mpr (integral_mono hf.integrable hg.integrable hfg)

lemma radius_pos (hf : Repulsive f) : 0 < radius f :=
  inv_pos.mpr (mul_pos hf.pos (Real.exp_pos _))

lemma raw_zero (hf : Repulsive f) : raw f 0 = 1 := by
  simp [raw, Tree.rooted_base hf]

lemma raw_pos (hd : 0 < d) (hf : Repulsive f) (n : ℕ) : 0 < raw f n :=
  mul_pos (pow_pos hf.pos n) (zero_lt_one.trans_le ((growthBounds hd hf).2.2.1 n).1)

lemma raw_upper (hd : 0 < d) (hf : Repulsive f) (n : ℕ) :
    raw f n ≤ (radius f)⁻¹ ^ n := by
  rw [radius,inv_inv,mul_pow]
  exact mul_le_mul_of_nonneg_left ((growthBounds hd hf).2.2.1 n).2 (pow_nonneg hf.pos.le _)

open Away

def impact (f h : Space d → ℝ) (k : ℕ) :=
  mass f ^ k * ∫ b, h b * avoid f b k

lemma avoid_meas (hf : Repulsive f) (k : ℕ) :
    Measurable (fun b => avoid f b k) := by
  have hp : Measurable (fun p : Space d × (Fin k → Space d) =>
      Test.kernel f (fun _ => 1) p.2 * background f p.1 p.2) :=
    ((Test.kernel_meas hf Test.unit_gate).comp measurable_snd).mul
      (Finset.measurable_prod _ fun i _ => measurable_const.sub (hf.meas.comp
        (((measurable_pi_apply i).comp measurable_snd).add measurable_fst)))
  exact (hp.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const _

lemma impact_bounds (hf : Repulsive f) (hh : Measurable h) (hi : Integrable h volume)
    (hp : ∀ x, 0 ≤ h x) {ε : ℝ} (he : ∀ x, h x ≤ ε) (k : ℕ) :
    0 ≤ impact f h k ∧ impact f h k ≤ mass h * raw f k ∧
      mass h * raw f k - impact f h k ≤ ε * (mass f * plain f k) * mass f ^ k := by
  have e0 := (hp 0).trans (he 0)
  have hv (b) := avoid_bound hf b k
  have hm : 0 < mass f := hf.pos
  have hn (b) : 0 ≤ h b * avoid f b k := mul_nonneg (hp _) (hv b).1
  have hu (b) : h b * avoid f b k ≤ h b * rooted f k :=
    mul_le_mul_of_nonneg_left (hv b).2 (hp b)
  have hint : Integrable (fun b => h b * avoid f b k) volume :=
    (hi.mul_const (rooted f k)).mono_nonneg (hh.mul (avoid_meas hf k)).aestronglyMeasurable
      (.of_forall hn) (.of_forall hu)
  have hm' : mass h * raw f k = mass f ^ k * (∫ b, h b * rooted f k) := by
    rw [integral_mul_const,raw,mass]
    ring
  rw [hm',impact]
  refine ⟨mul_nonneg (by positivity) (integral_nonneg hn),mul_le_mul_of_nonneg_left
    (integral_mono hint (hi.mul_const _) hu) (by positivity),?_⟩
  rw [←mul_sub,←integral_sub (hi.mul_const _) hint,mul_comm _ (mass f ^ k)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨hm1,hm2⟩ := plain_integral hf k
  rw [←hm2,←integral_const_mul]
  refine integral_mono ((hi.mul_const _).sub hint) (hm1.const_mul _) fun b => ?_
  change h b * rooted f k - h b * avoid f b k ≤ _
  rw [←mul_sub]
  exact mul_le_mul (he _) (sub_le_sub_left (mul_le_of_le_one_left
    (hv b).1 (sub_le_self _ (hf.nonneg b))) _) (sub_nonneg.mpr (hv b).2) e0

lemma loss (hd : 0 < d) (hf : Repulsive f) (hh : Measurable h) (hi : Integrable h volume)
    (hp : ∀ x, 0 ≤ h x) {ε : ℝ} (he : ∀ x, h x ≤ ε) (n : ℕ) :
    let m := convolution (impact f h) (raw f) n
    let b := mass h * convolution (raw f) (raw f) n
    0 ≤ m ∧ m ≤ b ∧ b-m ≤ ε * (n+1:ℝ) * raw f (n+1) := by
  dsimp only
  have hh' := impact_bounds hf hh hi hp he
  have hm : 0 < mass f := hf.pos
  unfold convolution
  rw [mul_sum]
  refine ⟨sum_nonneg fun k _ => mul_nonneg (hh' k).1 (raw_pos hd hf _).le,
    sum_le_sum fun k _ => ?_,?_⟩
  · rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh' k).2.1 (raw_pos hd hf _).le
  rw [←sum_sub_distrib]
  have hx : ε * (n+1:ℝ) * raw f (n+1) =
      ε * mass f ^ (n+1) * convolution (plain f) (rooted f) n := by
    rw [←plain_rates hf n,raw]
    ring
  rw [hx,convolution,mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [←mul_assoc,←sub_mul]
  refine (mul_le_mul_of_nonneg_right (hh' k).2.2 (raw_pos hd hf _).le).trans_eq ?_
  have heq : mass f ^ (n+1) = mass f ^ k * mass f ^ (n-k) * mass f := by
    rw [←pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk)),pow_succ]
  rw [heq,raw]
  ring


end
end MayerRatios.Variation
