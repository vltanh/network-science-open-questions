module

public import Entrance.InverseTests

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

namespace Inverse

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} {F : (Fin m → ℝ) → ℝ} {C : ℝ} {L : ℝ≥0}

def time (h : ℝ) (j : ℕ) := ((j:ℝ)+1)*h

def bit (u x : ℝ) := if u < x then (1:ℝ) else 0

def roundDown (r : ℕ) (h x : ℝ) := h * ∑ j ∈ range r, bit (time h j) x

def clipped (r : ℕ) (h : ℝ) (x : Fin m → ℝ) := fun i => roundDown r h (x i)

variable {h u x : ℝ} {r : ℕ}

theorem bit_meas (u : ℝ) : Measurable (bit u) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

theorem bit_bound (u x : ℝ) : |bit u x| ≤ 1 := by
  unfold bit
  split <;> norm_num

theorem bit_int {X : Ω → ℝ} (hx : Measurable X) (u : ℝ) :
    Integrable (fun ω => bit u (X ω)) μ :=
  Integrable.of_bound ((bit_meas u).comp hx).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact bit_bound _ _)

omit [IsProbabilityMeasure μ] in
theorem bit_mean {X : Ω → ℝ} (hx : Measurable X) (u : ℝ) :
    (∫ ω, bit u (X ω) ∂μ) = μ.real {ω | u < X ω} := by
  have he : (fun ω => bit u (X ω)) = {ω | u < X ω}.indicator 1 := by
    funext ω
    simp [bit,Set.indicator]
  rw [he,integral_indicator_one (measurableSet_lt measurable_const hx)]

theorem clipped_meas (r : ℕ) (h : ℝ) : Measurable (clipped (m := m) r h) :=
  Measurable.of_eval fun i => measurable_const.mul
    (Finset.measurable_fun_sum (range r) fun j _ => (bit_meas (time h j)).comp (measurable_pi_apply i))

theorem clipped_int {X : Ω → Fin m → ℝ} (hx : Measurable X)
    (r : ℕ) (h : ℝ) (i : Fin m) :
    Integrable (fun ω => clipped r h (X ω) i) μ :=
  (integrable_finsetSum (range r) (fun j _ => bit_int hx.eval (time h j))).const_mul _

theorem clipped_mean {X : Ω → Fin m → ℝ} (hx : Measurable X)
    (r : ℕ) (h : ℝ) (i : Fin m) :
    (∫ ω, clipped r h (X ω) i ∂μ) = h * ∑ j ∈ range r, μ.real {ω | time h j < X ω i} := by
  unfold clipped roundDown
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => bit_int (μ := μ) (hx.eval (a := i)) (time h j))]
  simp_rw [bit_mean (μ := μ) (hx.eval (a := i))]

theorem above (hh : 0 ≤ h) (hu : r * h < x) : roundDown r h x = r*h := by
  have he : ∀ j ∈ range r, bit (time h j) x = 1 := by
    intro j hj
    have hj' : (j:ℝ)+1 ≤ r := by exact_mod_cast mem_range.mp hj
    exact ite_eq_left ((mul_le_mul_of_nonneg_right hj' hh).trans_lt hu)
  rw [roundDown, sum_congr rfl he, sum_const, card_range, nsmul_eq_mul, mul_one, mul_comm]

theorem round_error (hh : 0 ≤ h) (hx : 0 ≤ x) (hu : x ≤ r*h) :
    dist x (roundDown r h x) ≤ h := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hu
    simp [le_antisymm hu hx,roundDown,hh]
  | succ r ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hu
    have hb : bit (time h r) x = 0 := by
      rw [bit,time,ite_eq_right (not_lt.mpr (by linarith))]
    have he : roundDown (r+1) h x = roundDown r h x := by
      rw [roundDown,sum_range_succ,hb,add_zero]
      rfl
    rw [he]
    rcases le_or_gt x (r*h) with hx' | hx'
    · exact ih hx'
    rw [above hh hx',Real.dist_eq,abs_of_pos (sub_pos.mpr hx')]
    linarith

theorem tail {X : Ω → Fin m → ℝ} (hx : Measurable X) (i : Fin m) :
    Tendsto (fun k : ℕ => μ.real {ω | (k:ℝ)+1 < X ω i}) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => ∫ ω, bit ((k:ℝ)+1) (X ω i) ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun _ => ((bit_meas _).comp hx.eval).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun _ => Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact bit_bound _ _
    · refine Eventually.of_forall fun ω => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (X ω i))] with k hk
      exact (ite_eq_right (not_lt.mpr (by linarith : X ω i ≤ (k:ℝ)+1))).symm
  simpa only [bit_mean (μ := μ) (hx.eval (a := i)),integral_zero] using h

def resolution (k : ℕ) := 1 / ((k:ℝ)+1)

theorem resolution_pos (k : ℕ) : 0 < resolution k := by unfold resolution; positivity

theorem end_time (k : ℕ) : ((k+1)^2:ℕ)*resolution k = (k:ℝ)+1 := by
  unfold resolution
  push_cast
  field_simp

def approx (k : ℕ) (X : Ω → Fin m → ℝ) := clipped ((k+1)^2) (resolution k) ∘ X

def bias (C : ℝ) (L : ℝ≥0) (μ : Measure Ω) (X : Ω → Fin m → ℝ) (k : ℕ) :=
  (L:ℝ) * resolution k + C * ∑ i, μ.real {ω | (k:ℝ)+1 < X ω i}

theorem approx_cost {X : Ω → Fin m → ℝ} (hx : Measurable X) (hp : ∀ ω i, 0 ≤ X ω i)
    (hf : LipschitzWith L F) (hC : ∀ x y, dist (F x) (F y) ≤ C) (k : ℕ) :
    dist (∫ ω, F (X ω) ∂μ) (∫ ω, F (approx k X ω) ∂μ) ≤ bias C L μ X k := by
  let E := fun i => {ω | (k:ℝ)+1 < X ω i}
  have he : MeasurableSet (⋃ i, E i) := MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const hx.eval
  have hh := (resolution_pos k).le
  have hm : Measurable (approx k X) := (clipped_meas _ _).comp hx
  have hd : ∀ ω ∉ ⋃ i, E i, dist (X ω) (approx k X ω) ≤ resolution k := by
    intro ω hω
    apply (dist_pi_le_iff hh).mpr
    intro i
    refine round_error hh (hp ω i) ?_
    rw [end_time]
    exact le_of_not_gt fun h => hω (Set.mem_iUnion.mpr ⟨i,h⟩)
  exact (exceptional_cost hx hm hf hC hh _ he hd).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (measureReal_iUnion_fintype_le E)
      (dist_nonneg.trans (hC 0 0))))

theorem bias_zero {X : Ω → Fin m → ℝ} (hx : Measurable X) (C : ℝ) (L : ℝ≥0) :
    Tendsto (bias C L μ X) atTop (𝓝 0) := by
  have he : Tendsto resolution atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := tendsto_finsetSum univ (fun i _ => tail (μ := μ) hx i)
  simpa only [sum_const_zero,mul_zero,add_zero] using!
    (he.const_mul (L:ℝ)).add (ht.const_mul C)

variable {S : ℕ → Type} [∀ n, MeasurableSpace (S n)]
  {P : ∀ n, Measure (S n)} [∀ n, IsProbabilityMeasure (P n)]
  {X : ∀ n, S n → Fin m → ℝ} {Y : Ω → Fin m → ℝ}

def Tails (P : ∀ n, Measure (S n)) (X : ∀ n, S n → Fin m → ℝ)
    (μ : Measure Ω) (Y : Ω → Fin m → ℝ) :=
  ∀ (i : Fin m) (u : ℝ), 0 < u →
    Tendsto (fun n => (P n).real {ω | u < X n ω i}) atTop (𝓝 (μ.real {ω | u < Y ω i}))

omit [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (P n)] in
theorem bias_limit (ht : Tails P X μ Y) (C : ℝ) (L : ℝ≥0) (k : ℕ) :
    Tendsto (fun n => bias C L (P n) (X n) k) atTop (𝓝 (bias C L μ Y k)) :=
  ((tendsto_finsetSum univ (fun i _ => ht i ((k:ℝ)+1) (by positivity))).const_mul C).const_add _

theorem clipped_limit (hx : ∀ n, Measurable (X n)) (hy : Measurable Y)
    (ht : Tails P X μ Y) (r : ℕ) (hh : 0 < h) (i : Fin m) :
    Tendsto (fun n => ∫ ω, clipped r h (X n ω) i ∂P n)
      atTop (𝓝 (∫ ω, clipped r h (Y ω) i ∂μ)) := by
  simp_rw [clipped_mean (hx _) r h i,clipped_mean hy r h i]
  exact (tendsto_finsetSum (range r) (fun j _ => ht i (time h j)
    (by unfold time; positivity))).const_mul _

theorem unclip (hx : ∀ n, Measurable (X n)) (hy : Measurable Y)
    (hX : ∀ n ω i, 0 ≤ X n ω i) (hY : ∀ ω i, 0 ≤ Y ω i)
    (ht : Tails P X μ Y) (ha : ∀ k, tests P (fun n => approx k (X n)) μ (approx k Y)) :
    tests P X μ Y := by
  intro f C L hf hC
  have he := bias_zero (μ := μ) hy C L
  have hg : Tendsto (fun k => ∫ ω, f (approx k Y ω) ∂μ) atTop (𝓝 (∫ ω, f (Y ω) ∂μ)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [he.eventually (gt_mem_nhds hε)] with k hk
    rw [dist_comm]
    exact (approx_cost hy hY hf hC k).trans_lt hk
  exact by_approximation (fun k => ha k f C L hf hC)
    (fun k => bias_limit ht C L k) (fun k n => approx_cost (hx n) (hX n) hf hC k) hg he

end Inverse

end Forward
end Entrance
