module

public import MayerRatios.GapBounds

@[expose] public section

namespace MayerRatios.Jacobi

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {s w : ℝ}

def transform (f : Space 1 → ℝ) (s w : ℝ) :=
  ∀ n : ℕ, (∫ L : ℝ in Set.Ici 0, Real.exp (-s*L) *
      gasCoeff f (sectionBox L) (n+1)) = (s^2)⁻¹ * w^n

lemma transform_int (hs : 0 < s) (hw : 0 < w) (ht : transform f s w) (n : ℕ) :
    IntegrableOn (fun L : ℝ => Real.exp (-s*L) * gasCoeff f (sectionBox L) (n+1))
      (Set.Ioi 0) := by
  by_contra h
  have he := ht n
  rw [integral_Ici_eq_integral_Ioi,integral_undef h] at he
  exact (show 0 < (s^2)⁻¹ * w^n by positivity).ne he

lemma part_majorant (hf : Repulsive f) (t r : ℝ) (hr : physicalPressure f t < r) :
    ∃ B : ℝ, ∀ n : ℕ, ∀ L : ℝ, 0 ≤ L →
      gasCoeff f (sectionBox L) n * Real.exp t ^ n ≤ Real.exp (r*L+B) := by
  have p := thermodynamic (by decide) hf
  have hr₀ := (p.2.1 t).1.trans hr.le
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((p.1 t).eventually (gt_mem_nhds hr))
  refine ⟨r*(N+2:ℝ),fun n L hL => ?_⟩
  let k := ⌈L⌉₊ + N + 1
  have hk : 0 < (k:ℝ) := by unfold k; positivity
  have ha : L ≤ (k:ℝ) := by
    unfold k
    push_cast
    linarith [Nat.le_ceil L]
  have hb : (k:ℝ) ≤ L+N+2 := by
    unfold k
    push_cast
    linarith [Nat.ceil_lt_add_one hL]
  have hv : volume (cube 1 k) ≠ ⊤ := finite_box _
  have hc := hN k (show N ≤ k by unfold k; omega)
  change boxPressure f k t < r at hc
  rw [boxPressure,pow_one] at hc
  refine (mul_le_mul_of_nonneg_right (section_mono hf n ha) (by positivity : 0 ≤
    Real.exp t ^ n)).trans ?_
  have ha' : HasSum (fun i => gasCoeff f (cube 1 k) i * Real.exp t ^ i)
      (realPartition f (cube 1 k) t) := Physical.partition_sum hf measurableSet_Icc hv t
  refine (ha'.summable.le_tsum n (fun i _ =>
    (Physical.majorize hf measurableSet_Icc hv t i).1)).trans ?_
  change realPartition f (cube 1 k) t ≤ _
  apply (Real.log_le_iff_le_exp (Physical.positive hf measurableSet_Icc hv t)).mp
  exact ((div_lt_iff₀ hk).mp hc).le.trans
    ((mul_le_mul_of_nonneg_left hb hr₀).trans_eq (by ring))

lemma above_pressure (hf : Repulsive f) (t : ℝ) (hs : physicalPressure f t < s)
    (hw : 0 < w) (ht : transform f s w) : Real.exp t * w ≤ 1 := by
  have hs₀ := ((thermodynamic (by decide) hf).2.1 t).1.trans_lt hs
  obtain ⟨r,hr,hr'⟩ := exists_between hs
  obtain ⟨B,hB⟩ := part_majorant hf t r hr
  let g := fun L => Real.exp B * Real.exp ((r-s)*L)
  have hu (n : ℕ) : (s^2)⁻¹ * Real.exp t * (Real.exp t * w)^n ≤ ∫ L in Set.Ioi 0, g L := by
    have h := ht n
    rw [integral_Ici_eq_integral_Ioi] at h
    rw [show (s^2)⁻¹ * Real.exp t * (Real.exp t * w)^n =
        ((s^2)⁻¹ * w^n) * Real.exp t ^ (n+1) by rw [mul_pow,pow_succ]; ring,
        ← h,← integral_mul_const]
    have hi : IntegrableOn g (Set.Ioi 0) :=
      Integrable.const_mul (integrableOn_exp_mul_Ioi (sub_neg.mpr hr') 0) _
    refine setIntegral_mono_on (Integrable.mul_const (transform_int hs₀ hw ht n) _) hi
      measurableSet_Ioi fun L hL => ?_
    simp only [g,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hB (n+1) L (le_of_lt hL))
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  by_contra! he
  have hv := (tendsto_pow_atTop_atTop_of_one_lt he).const_mul_atTop
    (show 0 < (s^2)⁻¹ * Real.exp t by positivity)
  obtain ⟨n,hn⟩ := (hv.eventually (eventually_gt_atTop (∫ L in Set.Ioi 0, g L))).exists
  exact (hu n).not_gt hn

lemma transform_ge (hf : Repulsive f) (hs : 0 < s) (hw : 0 < w)
    (ht : transform f s w) (N n : ℕ) :
    Real.exp (-s*N) / s * gasCoeff f (cube 1 N) (n+1) ≤ (s^2)⁻¹ * w^n := by
  let g := fun L : ℝ => Real.exp (-s*L) * gasCoeff f (sectionBox L) (n+1)
  have hi : IntegrableOn g (Set.Ioi 0) := transform_int hs hw ht n
  have hd := Set.Ioi_subset_Ioi (Nat.cast_nonneg (α := ℝ) N)
  rw [← ht n,integral_Ici_eq_integral_Ioi]
  refine le_trans ?_ (setIntegral_mono_set hi (Eventually.of_forall fun x =>
    mul_nonneg (Real.exp_pos _).le (section_nonneg hf _ x)) (Filter.Eventually.of_forall hd))
  have he : Real.exp (-s*N) / s = ∫ L in Set.Ioi (N:ℝ), Real.exp (-s*L) := by
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hs),neg_div_neg_eq]
  rw [he,← integral_mul_const]
  refine setIntegral_mono_on (Integrable.mul_const
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) _) _) (hi.mono_set hd)
    measurableSet_Ioi fun L hL => ?_
  exact mul_le_mul_of_nonneg_left (section_mono hf _ (le_of_lt hL)) (Real.exp_pos _).le

lemma transform_bound (hf : Repulsive f) (hs : 0 < s) (hw : 0 < w)
    (ht : transform f s w) (t : ℝ) (hl : Real.exp t * w < 1) (N : ℕ) :
    Real.exp (-s*N) * realPartition f (cube 1 N) t ≤
      1 + s * ((s^2)⁻¹ * Real.exp t * (1 - Real.exp t * w)⁻¹) := by
  have hp := Physical.partition_sum hf measurableSet_Icc (finite_box N) t
  rw [← hasSum_nat_add_iff' 1, sum_range_one,Canon.gas_zero f measurableSet_Icc,pow_zero,
    one_mul] at hp
  have hg := hasSum_geometric_of_lt_one (mul_nonneg (Real.exp_pos t).le hw.le) hl
  have hu := hasSum_le (f := fun n => Real.exp (-s*N) / s *
      (gasCoeff f (cube 1 N) (n+1) * Real.exp t^(n+1)))
    (fun n => show _ ≤ (s^2)⁻¹ * Real.exp t * (Real.exp t * w)^n from by
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right (transform_ge hf hs hw ht N n)
        (by positivity : 0 ≤ Real.exp t ^ (n+1))).trans_eq ?_
      rw [mul_pow,pow_succ]; ring)
    (hp.mul_left (Real.exp (-s*N) / s)) (hg.mul_left ((s^2)⁻¹ * Real.exp t))
  have h₁ := mul_le_mul_of_nonneg_left hu hs.le
  have h₂ : Real.exp (-s*N) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (by positivity))
  change s * (Real.exp (-s*N) / s * (realPartition f (cube 1 N) t - 1)) ≤ _ at h₁
  rw [show s * (Real.exp (-s*N) / s * (realPartition f (cube 1 N) t - 1)) =
    Real.exp (-s*N) * realPartition f (cube 1 N) t - Real.exp (-s*N) by field_simp] at h₁
  linarith only [h₁,h₂]

lemma below_pressure (hf : Repulsive f) (t : ℝ) (hs : 0 < s) (hw : 0 < w)
    (ht : transform f s w) (hp : s < physicalPressure f t) :
    1 ≤ Real.exp t * w := by
  by_contra! hl
  let M := 1 + s * ((s^2)⁻¹ * Real.exp t * (1 - Real.exp t * w)⁻¹)
  have hu := tendsto_const_nhds (x := s) |>.add
    (tendsto_natCast_atTop_atTop.const_div_atTop (Real.log M))
  rw [add_zero] at hu
  refine hp.not_ge (le_of_tendsto_of_tendsto ((thermodynamic (by decide) hf).1 t) hu ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hp' : 0 < realPartition f (cube 1 N) t := Physical.positive hf measurableSet_Icc
    (finite_box _) t
  have hh := Real.log_le_log (mul_pos (Real.exp_pos _) hp')
    (transform_bound hf hs hw ht t hl N)
  rw [Real.log_mul (Real.exp_pos _).ne' hp'.ne',Real.log_exp] at hh
  change boxPressure f N t ≤ s + Real.log M / N
  rw [boxPressure,pow_one,div_le_iff₀ (by positivity : 0 < (N:ℝ)),add_mul,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  unfold logPartition M
  linarith only [hh]

def numerator (b y : ℝ) := Real.exp (-3*y) + Real.exp (-6*y) - Real.exp (-b*y)

lemma weight_pos {b : ℝ} (hb : b ∈ Set.Icc (4:ℝ) 6) (hs : 0 < s) :
    0 < numerator b s / s := by
  refine div_pos ?_ hs
  have h : Real.exp (-b*s) ≤ Real.exp (-3*s) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith [hb.1]) hs.le)
  unfold numerator
  linarith only [h,Real.exp_pos (-6*s)]

lemma solve_gap {b : ℝ} (hb : b ∈ Set.Icc (4:ℝ) 6) (t : ℝ)
    (h : ∀ s, 0 < s → transform (shell b) s (numerator b s/s)) :
    physicalPressure (shell b) t = Real.exp t * numerator b (physicalPressure (shell b) t) := by
  let P := physicalPressure (shell b) t
  have hf := gas_shell b
  have hp : 0 ≤ P := ((thermodynamic (by decide) hf).2.1 t).1
  have hc : Continuous (fun y => Real.exp t * numerator b y) := by unfold numerator; fun_prop
  have hu : Real.exp t * numerator b P ≤ P := by
    refine le_of_tendsto_of_tendsto (hc.continuousWithinAt (x := P) (s := Set.Ioi P))
      (continuous_id.continuousWithinAt) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hs : 0 < y := hp.trans_lt hy
    have ha := above_pressure hf t hy (weight_pos hb hs) (h _ hs)
    rwa [← mul_div_assoc,div_le_iff₀ hs,one_mul] at ha
  have hP : 0 < P := by
    rcases hp.eq_or_lt with e|e
    · rw [← e] at hu
      simp [numerator] at hu
      exact ((Real.exp_pos t).not_ge hu).elim
    · exact e
  refine le_antisymm ?_ hu
  refine le_of_tendsto_of_tendsto (continuous_id.continuousWithinAt (x := P) (s := Set.Iio P))
    (hc.continuousWithinAt) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hP)]
    with y hy hs
  have ha := below_pressure hf t hs (weight_pos hb hs) (h _ hs) hy
  rwa [← mul_div_assoc,le_div_iff₀ hs,one_mul] at ha

end
end MayerRatios.Jacobi
