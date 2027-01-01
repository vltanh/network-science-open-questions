module

public import Entrance.Prefixes

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace Driver

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u : ℝ}

theorem tick_lp (h : DriverLaw μ B T c) (i : ℕ) (u : ℝ) :
    MemLp (fun ω => tick (c i) (T ω i) u) 2 μ := by
  have hs : MeasurableSet {ω | T ω i ≤ u} := measurableSet_le h.measurableT.eval measurable_const
  exact (((memLp_const (1:ℝ)).indicator hs.nullMeasurableSet).sub (memLp_const _)).const_mul _

theorem tick_variance (h : DriverLaw μ B T c) {i : ℕ} (hc : 0 ≤ c i) (hu : 0 ≤ u) :
    variance (fun ω => tick (c i) (T ω i) u) μ ≤ u * c i ^ 3 := by
  rcases hc.eq_or_lt with h0 | hp
  · simp [tick, ← h0]
    exact (variance_zero μ).le
  let E := {ω | T ω i ≤ u}
  let F := E.indicator (fun _ => (1:ℝ))
  have he : MeasurableSet E := measurableSet_le h.measurableT.eval measurable_const
  have hf : MemLp F 2 μ := (memLp_const _).indicator he.nullMeasurableSet
  have hsq : F ^ 2 = F := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [F, hω]
  have hpr : μ.real E ≤ u * c i := by
    have hcomp : E = {ω | u < T ω i}ᶜ := by ext; simp [E]
    rw [hcomp, measureReal_compl (measurableSet_lt measurable_const h.measurableT.eval),
      probReal_univ, h.survival i hp _ hu]
    linarith [Real.one_sub_le_exp_neg (u*c i)]
  have heq : variance F μ ≤ u*c i := by
    rw [variance_eq_sub hf, hsq]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    simpa [F, integral_indicator he, setIntegral_const] using hpr
  change variance (fun ω => c i * (F ω - c i*u)) μ ≤ _
  rw [variance_const_mul, variance_sub_const hf.aestronglyMeasurable]
  exact (mul_le_mul_of_nonneg_left heq (sq_nonneg _)).trans (le_of_eq (by ring))

theorem jumps_lp (h : DriverLaw μ B T c) (I : Finset ℕ) (u : ℝ) :
    MemLp (fun ω => jumps I c (T ω) u) 2 μ :=
  memLp_finsetSum I fun i _ => tick_lp h i u

theorem jumps_variance (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hu : 0 ≤ u) (I : Finset ℕ) :
    (∫ ω, jumps I c (T ω) u ^ 2 ∂μ) - (∫ ω, jumps I c (T ω) u ∂μ)^2 ≤
      u * ∑ i ∈ I, c i ^ 3 := by
  let X (i : ℕ) (ω : Ω) := tick (c i) (T ω i) u
  have hi : (↑I : Set ℕ).Pairwise (fun i j => IndepFun (X i) (X j) μ) :=
    fun i _ j _ hij => (h.clocks.indepFun hij).comp
      (measurable_tick (c i) u) (measurable_tick (c j) u)
  have hsum : (fun ω => jumps I c (T ω) u) = ∑ i ∈ I, X i := by
    funext ω
    simp [jumps, X]
  have hv := IndepFun.variance_sum (fun i _ => tick_lp h i u) hi
  have he := variance_eq_sub (jumps_lp h I u)
  simp only [Pi.pow_apply] at he
  rw [← he, hsum, hv, mul_sum]
  exact sum_le_sum fun i _ => tick_variance h (hc i) hu

theorem jumps_mean (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i) (hu : 0 ≤ u)
    (I : Finset ℕ) :
    (∫ ω, jumps I c (T ω) u ∂μ) = -∑ i ∈ I, penalty (c i) u := by
  unfold jumps
  rw [integral_finsetSum I (fun i _ => integrable_tick h i u), ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [tick_mean h (hc i) hu]
  unfold penalty
  ring

theorem jumps_range (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i) (hu : 0 ≤ u)
    (I : Finset ℕ) :
    -(u^2/2 * ∑ i ∈ I, c i ^ 3) ≤ (∫ ω, jumps I c (T ω) u ∂μ) ∧
      (∫ ω, jumps I c (T ω) u ∂μ) ≤ 0 := by
  rw [jumps_mean h hc hu, mul_sum]
  exact ⟨neg_le_neg (sum_le_sum fun i _ => (penalty_bounds (hc i) hu).2),
    neg_nonpos.mpr (sum_nonneg fun i _ => (penalty_bounds (hc i) hu).1)⟩

def scale (k : ℕ) := (1/2:ℝ)^k

def tolerance (k : ℕ) := (scale k)^8 / ((k:ℝ)+1)^4

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

theorem scale_le (k : ℕ) : scale k ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem scale_sum : Summable scale :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by
  have := scale_pos k
  unfold tolerance
  positivity

theorem cut_exists (hs : Summable (fun i => c i ^ 3)) (k : ℕ) :
    {m : ℕ | jumpCubic c - ∑ i ∈ range m, c i^3 ≤ tolerance k}.Nonempty := by
  have ht : Tendsto (fun m : ℕ => jumpCubic c - ∑ i ∈ range m, c i^3) atTop (𝓝 0) := by
    simpa [jumpCubic] using (tendsto_const_nhds (x := jumpCubic c)).sub hs.hasSum.tendsto_sum_nat
  exact (ht.eventually (ge_mem_nhds (tolerance_pos k))).exists

theorem cut_strict (hs : Summable (fun i => c i ^ 3)) : StrictMono (jumpCut c) := by
  intro k l hkl
  apply add_lt_add_of_lt_of_le hkl
  apply Nat.sInf_le
  have he : tolerance l ≤ tolerance k := by
    unfold tolerance scale
    have hq := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hkl.le
    gcongr
  exact le_trans (Nat.sInf_mem (cut_exists hs l)) he

theorem cut_cubic (hc : ∀ i, 0 ≤ c i) (hs : Summable (fun i => c i ^ 3))
    {k l : ℕ} (hl : jumpCut c k ≤ l) :
    ∑ i ∈ range l \ range (jumpCut c k), c i^3 ≤ tolerance k := by
  let m := sInf {m : ℕ | jumpCubic c - ∑ i ∈ range m, c i^3 ≤ tolerance k}
  have hm : jumpCubic c - ∑ i ∈ range m, c i^3 ≤ tolerance k := Nat.sInf_mem (cut_exists hs k)
  have hmk : m ≤ jumpCut c k := Nat.le_add_left _ _
  rw [sum_sdiff_eq_sub (range_mono hl)]
  exact (sub_le_sub (hs.sum_le_tsum _ fun i _ => pow_nonneg (hc i) _)
    (sum_le_sum_of_subset_of_nonneg (range_mono hmk) fun i _ _ => pow_nonneg (hc i) _)).trans hm

theorem cut_square (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hs : Summable (fun i => c i ^ 3)) {k l : ℕ} (hl : jumpCut c k ≤ l) :
    let I := range l \ range (jumpCut c k)
    let u := (k:ℝ)+1
    (∫ ω, jumps I c (T ω) u ^ 2 ∂μ) ≤ 2 * scale k ^ 4 := by
  intro I u
  let C := ∑ i ∈ I, c i ^ 3
  have hC : 0 ≤ C := sum_nonneg fun i _ => pow_nonneg (hc i) _
  have hu : 1 ≤ u := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hcub : C * u^4 ≤ scale k ^ 8 := (le_div_iff₀ (by unfold u; positivity : 0 < u^4)).mp
    (cut_cubic hc hs hl)
  have hs₁ : u*C ≤ scale k^4 :=
    calc u*C = C*u^1 := by ring
         _ ≤ C*u^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide : 1 ≤ 4)) hC
         _ ≤ scale k ^ 8 := hcub
         _ ≤ scale k ^ 4 := pow_le_pow_of_le_one (scale_pos _).le (scale_le _) (by decide)
  have hs₂ : u^2/2*C ≤ scale k^2 :=
    calc u^2/2*C ≤ C*u^2 := by nlinarith [mul_nonneg (sq_nonneg u) hC]
         _ ≤ C*u^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide : 2 ≤ 4)) hC
         _ ≤ scale k ^ 8 := hcub
         _ ≤ scale k ^ 2 := pow_le_pow_of_le_one (scale_pos _).le (scale_le _) (by decide)
  have hM := jumps_range h hc (zero_le_one.trans hu) I
  have hvar := jumps_variance h hc (zero_le_one.trans hu) I
  let M := ∫ ω, jumps I c (T ω) u ∂μ
  have hb : -M ≤ scale k ^ 2 := le_trans (neg_le.mp hM.1) hs₂
  have hsq : (-M)^2 ≤ (scale k ^ 2)^2 := pow_le_pow_left₀ (neg_nonneg.mpr hM.2) hb 2
  unfold M at hsq
  unfold C at hs₁
  linarith

theorem cut_first (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hs : Summable (fun i => c i ^ 3)) {k l : ℕ} (hl : jumpCut c k ≤ l) :
    let I := range l \ range (jumpCut c k)
    let u := (k:ℝ)+1
    (∫ ω, |jumps I c (T ω) u| ∂μ) ≤ 2 * scale k ^ 2 := by
  intro I u
  let X ω := jumps I c (T ω) u
  let d := scale k
  have hd : 0 < d := scale_pos k
  have hX : Integrable X μ := integrable_jumps h I u
  have hL : Integrable (fun ω => X ω ^ 2) μ := (jumps_lp h I u).integrable_sq
  have hm : (∫ ω, 2*d^2*|X ω| ∂μ) ≤ ∫ ω, X ω ^ 2 + d^4 ∂μ := by
    refine integral_mono (hX.abs.const_mul _) (hL.add (integrable_const _)) fun ω => ?_
    nlinarith [sq_nonneg (|X ω|-d^2), sq_abs (X ω)]
  rw [integral_const_mul, integral_add hL (integrable_const _), integral_const,
    probReal_univ, one_smul] at hm
  have hb : (∫ ω, X ω ^ 2 ∂μ) ≤ 2 * d ^ 4 := cut_square h hc hs hl
  change (∫ ω, |X ω| ∂μ) ≤ 2*d^2
  apply le_of_mul_le_mul_left _ (show 0 < 2*d^2 by positivity)
  linarith [show 0 ≤ d^4 by positivity]

omit [MeasurableSpace Ω] in
theorem jumps_difference (T : Ω → ℕ → ℝ) (c : ℕ → ℝ)
    {m l : ℕ} (hml : m ≤ l) (ω : Ω) (u : ℝ) :
    jumps (range l \ range m) c (T ω) u =
      jumpPrefix c T l ω u - jumpPrefix c T m ω u :=
  sum_sdiff_eq_sub (range_mono hml)

def deviations (c : ℕ → ℝ) (T : Ω → ℕ → ℝ) (k l : ℕ) : Set Ω :=
  crosses (fun ω w => |jumpPrefix c T l ω w - jumpPrefix c T (jumpCut c k) ω w|)
    (scale k) ((k:ℝ)+1)

theorem deviation_bound (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hs : Summable (fun i => c i ^ 3)) {k l : ℕ} (hl : jumpCut c k ≤ l) :
    μ.real (deviations c T k l) ≤ 4 * scale k := by
  let I := range l \ range (jumpCut c k)
  let u := (k:ℝ)+1
  have hu : 0 ≤ u := by unfold u; positivity
  have he : (fun ω w => |signal I c 0 B T ω w|) =
      (fun ω w => |jumpPrefix c T l ω w - jumpPrefix c T (jumpCut c k) ω w|) := by
    funext ω w
    simp only [signal, zero_mul, zero_add, abs_neg, I, jumps_difference T c hl]
  have hmax := (signal_rising h hc I 0).absolute hu
    (fun ω w _ => signal_right h _ _ _ _) (scale_pos k)
  rw [he] at hmax
  refine hmax.trans ((div_le_iff₀ (scale_pos k)).mpr ?_)
  have h₁ : (∫ ω, |jumps I c (T ω) u| ∂μ) ≤ 2 * scale k ^ 2 := cut_first h hc hs hl
  simp only [signal, zero_mul, zero_add, abs_neg]
  linarith

theorem cut_ae (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hs : Summable (fun i => c i ^ 3)) {φ : ℕ → ℕ} (hp : ∀ k, jumpCut c k ≤ φ k) :
    ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, ∀ w ∈ Set.Icc (0:ℝ) ((k:ℝ)+1),
      |jumpPrefix c T (φ k) ω w - jumpPrefix c T (jumpCut c k) ω w| ≤ scale k := by
  let E k := deviations c T k (φ k)
  have hf : ∑' k, μ (E k) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (tsum_le_tsum fun k => ?_)
      (scale_sum.mul_left 4).tsum_ofReal_lt_top
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _)
      (mul_nonneg (by norm_num) (scale_pos k).le)).mpr (deviation_bound h hc hs (hp k))
  filter_upwards [ae_eventually_notMem hf] with ω hω
  filter_upwards [hω] with k hk
  exact fun w hw => le_of_not_gt fun hgt => hk ⟨w, hw, hgt⟩

end Driver

end Entrance
