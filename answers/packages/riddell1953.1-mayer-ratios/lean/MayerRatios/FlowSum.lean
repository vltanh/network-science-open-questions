module

public import MayerRatios.FlowBound
public import MayerRatios.VarySlope

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f g h : Space d → ℝ}

namespace Path

variable {p : ℝ → ℕ → ℝ} {H A ε : ℝ} {u : ℕ → ℝ}
  (hp : Path p H A ε)
  (hu : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, p t i ≤ u i)
  (hu₀ : Summable u) (hu₁ : Summable (weighted u))
  (hu₂ : Summable fun i : ℕ => i * weighted u i)

include hp hu

lemma cap_nonneg (i : ℕ) : 0 ≤ u i :=
  (hp.nonneg 0 (by simp) i).trans (hu 0 (by simp) i)

lemma wbound {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    0 ≤ weighted (p t) i ∧ weighted (p t) i ≤ weighted u i :=
  ⟨mul_nonneg (by positivity) (hp.nonneg t ht i),
    mul_le_mul_of_nonneg_left (hu t ht i) (by positivity)⟩

lemma join_bound {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    join (p t) i ≤ join u i := by
  cases i with
  | zero => simp [join, forward]
  | succ i =>
    rw [weighted_conv,weighted_conv,convolution,convolution]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by positivity)
    exact mul_le_mul (hu t ht _) (hu t ht _) (hp.nonneg t ht _) (cap_nonneg hp hu _)

include hu₀

lemma on_sum {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Summable (p t) :=
  Summable.of_nonneg_of_le (hp.nonneg t ht) (hu t ht) hu₀

lemma sum_cont : ContinuousOn (fun t => ∑' i, p t i) (Set.Icc 0 1) := by
  refine continuousOn_tsum hp.cont hu₀ fun i t ht => ?_
  rw [Real.norm_of_nonneg (hp.nonneg t ht i)]
  exact hu t ht i

lemma below (hH : 0 ≤ H) (h₀ : HasSum (p 0) A) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∑' i, p t i ≤ A :=
  le_of_tendsto ((on_sum hp hu hu₀ ht).hasSum.tendsto_sum_nat)
    (Eventually.of_forall fun N => forward_bound hp hH h₀ N t ht)

include hu₁

lemma derivative (hH : 0 ≤ H) (hA : 0 ≤ A)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => ∑' i, p s i)
      (∑' i, deriv (fun s => p s i) t) t ∧
      Summable (fun i => deriv (fun s => p s i) t) := by
  let B := fun i => H * join u i + H*A*weighted u i
  have hs : Summable B := ((join_sum hu₀.hasSum hu₁.hasSum).summable.mul_left H).add
    (hu₁.mul_left (H*A))
  have hb (i : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
      ‖deriv (fun t => p t i) s‖ ≤ B i := by
    obtain ⟨a,ha,hp₀,hp₁,_⟩ := hp.rate s hs i
    have he := Set.Ioo_subset_Icc_self hs
    obtain ⟨h₁,h₂⟩ := wbound hp hu he i
    have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hH hA)
    have h₄ := mul_le_mul_of_nonneg_left (join_bound hp hu he i) hH
    have h₅ := mul_nonneg hH (join_nonneg (cap_nonneg hp hu) i)
    have h₆ := mul_nonneg (mul_nonneg hH hA) h₁
    rw [ha.deriv,Real.norm_eq_abs]
    unfold B
    exact abs_le.mpr ⟨by linarith only [hp₀,h₃,h₅],by linarith only [hp₁,h₃,h₄,h₆]⟩
  refine ⟨hasDerivAt_tsum_of_isPreconnected (g := fun i s => p s i)
    (g' := fun i s => deriv (fun r => p r i) s) hs isOpen_Ioo isPreconnected_Ioo ?_ hb
    ht (on_sum hp hu hu₀ (Set.Ioo_subset_Icc_self ht)) ht,
    Summable.of_norm_bounded hs (fun i => hb i t ht)⟩
  intro i s h
  obtain ⟨_,hd,_⟩ := hp.rate s h i
  exact hd.differentiableAt.hasDerivAt


lemma lower_total (hH : 0 ≤ H) (hA : 0 ≤ A) (h₀ : HasSum (p 0) A) {v : ℕ → ℝ}
    (hv : Summable v) (hE : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ i,
      H * join (p t) i - (deriv (fun s => p s i) t + H*A * weighted (p t) i) ≤ v i)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    let K := H * ∑' i, weighted u i
    let M := ∑' i, v i
    ∃ b, HasDerivAt (fun s => A - ∑' i, p s i) b t ∧ b ≤ K * (A - ∑' i, p t i) + M := by
  intro K M
  obtain ⟨hder,hs⟩ := derivative hp hu hu₀ hu₁ hH hA ht
  refine ⟨_,hder.const_sub _,?_⟩
  have ht' := Set.Ioo_subset_Icc_self ht
  have hwt : Summable (weighted (p t)) :=
    Summable.of_nonneg_of_le (fun i => (wbound hp hu ht' i).1)
      (fun i => (wbound hp hu ht' i).2) hu₁
  have hs' := join_sum (on_sum hp hu hu₀ ht').hasSum hwt.hasSum
  have hmain := hasSum_le (hE t ht) ((hs'.mul_left H).sub (hs.hasSum.add (hwt.hasSum.mul_left (H*A))))
    hv.hasSum
  have haux := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hasSum_le (fun i => (wbound hp hu ht' i).2)
      hwt.hasSum hu₁.hasSum) hH) (sub_nonneg.mpr (below hp hu hu₀ hH h₀ ht'))
  unfold K M
  linarith only [hmain,haux]

lemma uniform_error (hH : 0 ≤ H) (hA : 0 ≤ A) (h₀ : HasSum (p 0) A) {v : ℕ → ℝ}
    (hv : Summable v) (hE : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ i,
      H * join (p t) i - (deriv (fun s => p s i) t + H*A * weighted (p t) i) ≤ v i) :
    let K := H * ∑' i, weighted u i
    let M := ∑' i, v i
    0 ≤ A - ∑' i, p 1 i ∧ A - ∑' i, p 1 i ≤ M * Real.exp (K+1) := by
  intro K M
  let B := fun t => A - ∑' i, p t i
  let F := fun t => B t + M
  have hK : 0 ≤ K := mul_nonneg hH (tsum_nonneg (fun i =>
    mul_nonneg (by positivity) (cap_nonneg hp hu i)))
  have hM : 0 ≤ M := by
    apply tsum_nonneg
    intro i
    have ht : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
    obtain ⟨_,hb,_,h,_⟩ := hp.rate _ ht i
    refine le_trans ?_ (hE _ ht i)
    rw [hb.deriv]
    exact sub_nonneg.mpr h
  have hB (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ B t :=
    sub_nonneg.mpr (below hp hu hu₀ hH h₀ ht)
  have hdiff : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ∃ b, HasDerivAt F b t ∧ b ≤ (K+1) * F t := by
    intro t ht
    obtain ⟨b,hb,h⟩ := lower_total hp hu hu₀ hu₁ hH hA h₀ hv hE ht
    refine ⟨b,hb.add_const _,h.trans ?_⟩
    change K * B t + M ≤ (K+1)*(B t + M)
    linarith only [hB t (Set.Ioo_subset_Icc_self ht),mul_nonneg hK hM]
  have hc : ContinuousOn F (Set.Icc 0 1) :=
    (continuousOn_const.sub (sum_cont hp hu hu₀)).add continuousOn_const
  have h := integrating_factor hc (S := fun _ => K+1) continuousOn_const hdiff 1 (by simp)
  have hzero : F 0 = M := by simp [F,B,h₀.tsum_eq]
  rw [intervalIntegral.integral_const,sub_zero,one_smul,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),hzero] at h
  exact ⟨hB 1 (by simp), (le_add_of_nonneg_right hM).trans h⟩

include hu₂

lemma error_bound (hH : 0 ≤ H) (hA : 0 ≤ A) (h₀ : HasSum (p 0) A) (he : 0 ≤ ε) :
    let K := H * ∑' i, weighted u i
    let M := ∑' i : ℕ, i * weighted u i
    0 ≤ A - ∑' i, p 1 i ∧ A - ∑' i, p 1 i ≤ ε * (M * Real.exp (K+1)) := by
  have hE (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : ℕ) :
      H * join (p t) i - (deriv (fun s => p s i) t + H*A * weighted (p t) i) ≤
        ε * (i * weighted u i) := by
    obtain ⟨_,h,_,_,hb⟩ := hp.rate t ht i
    rw [h.deriv,←mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left (wbound hp hu (Set.Ioo_subset_Icc_self ht) i).2
      (by positivity))
  have h := uniform_error hp hu hu₀ hu₁ hH hA h₀ (hu₂.mul_left ε) hE
  dsimp only at h
  rw [tsum_mul_left,mul_assoc] at h
  exact h

end Path

end
end MayerRatios.Variation
