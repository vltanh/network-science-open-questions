module

public import MayerRatios.VaryBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f g h : Space d → ℝ}

def weighted (u : ℕ → ℝ) (n : ℕ) := (n+1:ℝ) * u n

def join (u : ℕ → ℝ) := forward (convolution u (weighted u))

lemma weighted_conv (u : ℕ → ℝ) (n : ℕ) :
    join u (n+1) = (n+2:ℝ)/2 * convolution u u n := by
  simp only [join, forward, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, convolution]
  let p := fun i => u i * weighted u (n-i)
  have h : ∑ j ∈ range (n+1), (p j + p (n-j)) =
      (n+2:ℝ) * convolution u u n := by
    rw [convolution,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have e := Nat.le_of_lt_succ (mem_range.mp hi)
    dsimp only [p,weighted]
    rw [Nat.sub_sub_self e,Nat.cast_sub e]
    ring
  rw [sum_add_distrib] at h
  have hr := sum_range_reflect p (n+1)
  simp only [Nat.add_sub_cancel] at hr
  rw [hr,convolution] at h
  dsimp only [p] at h
  linarith only [h]

lemma join_nonneg {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (n : ℕ) : 0 ≤ join u n := by
  cases n with
  | zero => simp [join,forward]
  | succ n =>
    rw [weighted_conv,convolution]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (hu _) (hu _))

lemma join_sum {u : ℕ → ℝ} {a b : ℝ} (ha : HasSum u a) (hb : HasSum (weighted u) b) :
    HasSum (join u) (a*b) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [join,forward,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,sum_range_one,ite_true,
    sub_zero]
  have h := hasSum_sum_range_mul_of_summable_norm ha.summable.norm hb.summable.norm
  rwa [ha.tsum_eq,hb.tsum_eq] at h

lemma join_cap {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (N : ℕ) :
    ∑ i ∈ range N, join u i ≤ (∑ i ∈ range N, u i) * ∑ i ∈ range N, weighted u i := by
  let v := fun i => if i ∈ range N then u i else 0
  have hv : HasSum v (∑ i ∈ range N, u i) := by
    have e : (∑ i ∈ range N, u i) = ∑ i ∈ range N, v i :=
      sum_congr rfl fun _ hi => (ite_eq_left hi).symm
    rw [e]
    exact hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right hi
  have hw : HasSum (weighted v) (∑ i ∈ range N, weighted u i) := by
    have e : (∑ i ∈ range N, weighted u i) = ∑ i ∈ range N, weighted v i := by
      refine sum_congr rfl fun i hi => ?_
      simp only [weighted,v,ite_eq_left hi]
    rw [e]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by simp only [weighted,v,ite_eq_right hi,mul_zero]
  have hv' (i) : 0 ≤ v i := by unfold v; split <;> [exact hu _; exact le_rfl]
  refine le_trans ?_ ((join_sum hv hw).summable.sum_le_tsum (range N)
    (fun i _ => join_nonneg hv' i) |>.trans_eq (join_sum hv hw).tsum_eq)
  refine le_of_eq (sum_congr rfl ?_)
  rintro (_ | k) hk
  · simp [join,forward]
  rw [weighted_conv,weighted_conv,convolution,convolution]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hn := mem_range.mp hk
  simp [v, show i < N by omega,show k-i < N by omega]

def curve (H A y t : ℝ) := y * Real.exp (-H*t*A)

def parcel (f g : Space d → ℝ) (H A y t : ℝ) (n : ℕ) :=
  raw (blend f g t) n * curve H A y t ^ (n+1)

def tally (f g : Space d → ℝ) (H A y : ℝ) (N : ℕ) (t : ℝ) :=
  ∑ n ∈ range N, parcel f g H A y t n

lemma curve_pos (H A : ℝ) {y : ℝ} (hy : 0 < y) (t : ℝ) : 0 < curve H A y t :=
  mul_pos hy (Real.exp_pos _)

lemma curve_d (H A y t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => curve H A y s ^ (n+1)) (-H*A*(n+1:ℝ)*curve H A y t ^ (n+1)) t := by
  have hp : HasDerivAt (curve H A y) (-H*A*curve H A y t) t := by
    convert (((((hasDerivAt_id' t).const_mul (-H)).mul_const A).exp).const_mul y) using 1
    · rfl
    · rw [curve]
      ring
  convert hp.pow (n+1) using 1
  simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
  ring

/-- Evolution of the terms along a characteristic. The derivative gain
is capped by the Cauchy product, with a loss controlled by the bond height. -/
structure Path (p : ℝ → ℕ → ℝ) (H A ε : ℝ) : Prop where
  cont : ∀ n, ContinuousOn (fun t => p t n) (Set.Icc 0 1)
  nonneg : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ n, 0 ≤ p t n
  rate : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ n : ℕ, ∃ b : ℝ, HasDerivAt (fun s => p s n) b t ∧
    0 ≤ b + H*A*weighted (p t) n ∧
    b + H*A*weighted (p t) n ≤ H * join (p t) n ∧
    H * join (p t) n - (b + H*A*weighted (p t) n) ≤ ε * (n:ℝ) * weighted (p t) n

lemma integrating_factor {F S : ℝ → ℝ}
    (hc : ContinuousOn F (Set.Icc 0 1)) (hs : ContinuousOn S (Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ b, HasDerivAt F b t ∧ b ≤ S t * F t) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, F t * Real.exp (-(∫ u in (0:ℝ)..t, S u)) ≤ F 0 := by
  let G := fun t : ℝ => ∫ u in (0:ℝ)..t, S u
  have hg : ContinuousOn G (Set.Icc 0 1) := by
    rw [← Set.uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval
      ((hs.integrableOn_Icc).mono_set (by rw [Set.uIcc_of_le zero_le_one]))
  have hdiff (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt G (S t) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · exact (hs.mono (by rw [Set.uIcc_of_le ht.1.le]; exact Set.Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hs.mono Set.Ioo_subset_Icc_self) _ ht
    · exact hs.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have h : AntitoneOn (fun t => F t * Real.exp (-G t)) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.mul hg.neg.rexp) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      obtain ⟨b,hb,_⟩ := hd t ht
      exact (hb.mul (hdiff t ht).neg.exp).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨b,hb,hb'⟩ := hd t ht
      have he : HasDerivAt (fun s => F s * Real.exp (-G s))
          ((b - S t * F t) * Real.exp (-G t)) t := by
        convert hb.mul (hdiff t ht).neg.exp using 1
        simp only [Pi.neg_apply]
        ring
      rw [he.deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb') (Real.exp_pos _).le
  intro t ht
  simpa [G] using h (by simp) ht ht.1

lemma forward_bound {p : ℝ → ℕ → ℝ} {H A ε : ℝ} (hp : Path p H A ε)
    (hH : 0 ≤ H) (h₀ : HasSum (p 0) A) (N : ℕ) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i ∈ range N, p t i) ≤ A := by
  let W := fun t => ∑ i ∈ range N, p t i
  have hcont : ContinuousOn W (Set.Icc 0 1) :=
    continuousOn_finsetSum _ (fun i _ => hp.cont i)
  have h₁ : W 0 ≤ A :=
    (h₀.summable.sum_le_tsum (range N) fun i _ => hp.nonneg 0 (by simp) i).trans_eq h₀.tsum_eq
  have hderiv (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
      ∃ b, HasDerivAt W b t ∧ b ≤ H * (W t - A) * ∑ i ∈ range N, weighted (p t) i := by
    choose D hD h₁ h₂ h₃ using hp.rate t ht
    refine ⟨_,HasDerivAt.fun_sum (u := range N) (fun i _ => hD i),?_⟩
    have h := sum_le_sum (s := range N) (fun i _ => h₂ i)
    rw [sum_add_distrib,← mul_sum,← mul_sum] at h
    have hb := h.trans (mul_le_mul_of_nonneg_left
      (join_cap (hp.nonneg t ⟨ht.1.le,ht.2.le⟩) N) hH)
    unfold W
    linarith only [hb]
  let S := fun t => H * ∑ i ∈ range N, weighted (p t) i
  have hs : ContinuousOn S (Set.Icc 0 1) := continuousOn_const.mul
    (continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul (hp.cont i)))
  have h : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ b, HasDerivAt (fun s => W s - A) b t ∧
      b ≤ S t * (W t - A) := by
    intro t ht
    obtain ⟨b,hb,hb'⟩ := hderiv t ht
    exact ⟨b,hb.sub_const _,hb'.trans_eq (by unfold S; ring)⟩
  intro t ht
  have hh := (integrating_factor (hcont.sub continuousOn_const) hs h t ht).trans
    (sub_nonpos.mpr h₁)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hh (Real.exp_pos _))

end
end MayerRatios.Variation
