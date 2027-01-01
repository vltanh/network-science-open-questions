module

public import Entrance.Oscillation

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace ProfileLaw

open Driver

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {X : Ω → ℝ → ℝ}
  {u v h ε M : ℝ} {n : ℕ}

theorem index_nonempty (n : ℕ) : (range (n+1)).Nonempty :=
  ⟨0, mem_range.mpr (Nat.succ_pos n)⟩

def grid (n : ℕ) (h : ℝ) (x : ℝ → ℝ) :=
  (range (n+1)).sup' (index_nonempty n) (fun i => x ((i:ℝ)*h))

theorem grid_le {x : ℝ → ℝ} {z : ℝ} (h : ℝ) (n : ℕ)
    (hx : ∀ i : ℕ, i ≤ n → x ((i:ℝ)*h) ≤ z) : grid n h x ≤ z := by
  rw [grid, sup'_le_iff]
  exact fun i hi => hx _ (Nat.le_of_lt_succ (mem_range.mp hi))

theorem le_grid {i n : ℕ} (hi : i ≤ n) (h : ℝ) (x : ℝ → ℝ) :
    x ((i:ℝ)*h) ≤ grid n h x :=
  le_sup' (fun j : ℕ => x ((j:ℝ)*h)) (mem_range.mpr (Nat.lt_succ_of_le hi))

theorem measurable_grid (n : ℕ) (h : ℝ) (hx : ∀ w, Measurable (fun ω => X ω w)) :
    Measurable (fun ω => grid n h (X ω)) := by
  apply measurable_of_Ioi
  intro z
  have he : (fun ω => grid n h (X ω)) ⁻¹' Set.Ioi z =
      ⋃ i ∈ range (n+1), {ω | z < X ω ((i:ℝ)*h)} := by
    ext ω
    simp [grid, lt_sup'_iff]
  rw [he]
  exact MeasurableSet.biUnion (range (n+1)).countable_toSet fun _ _ =>
    measurableSet_lt measurable_const (hx _)

theorem grid_time (hh : 0 ≤ h) (he : (n:ℝ)*h = u) {i : ℕ} (hi : i ≤ n) :
    (i:ℝ)*h ∈ Set.Icc (0:ℝ) u :=
  ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh).trans_eq he⟩

omit [MeasurableSpace Ω] in
theorem grid_peak {ω : Ω} (hh : 0 ≤ h) (he : (n:ℝ)*h = u)
    (hb : BddAbove (X ω '' Set.Icc 0 u)) :
    grid n h (X ω) ≤ peak X u ω :=
  grid_le _ _ fun _ hi => le_csSup hb (Set.mem_image_of_mem _ (grid_time hh he hi))

omit [MeasurableSpace Ω] in
theorem grid_gap (hh : 0 < h) (he : (n:ℝ)*h = u)
    (hb : ∀ ω, BddAbove (X ω '' Set.Icc 0 u)) :
    {ω | ε < |peak X u ω - grid n h (X ω)|} ⊆
      ⋃ j ∈ range (n+1), crosses (step X ((j:ℝ)*h)) ε h := by
  intro ω hω
  change ε < |peak X u ω - grid n h (X ω)| at hω
  rw [abs_of_nonneg (sub_nonneg.mpr (grid_peak hh.le he (hb ω))),
    lt_sub_iff_add_lt] at hω
  have hu : 0 ≤ u := he ▸ by positivity
  obtain ⟨w, hw, hw'⟩ := (Set.ext_iff.mp
    (peak_event (X := X) (z := ε + grid n h (X ω)) hu hb) ω).mp hω
  let j := ⌊w/h⌋₊
  have hleft : (j:ℝ)*h ≤ w := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hw.1 hh.le))
  have hright : w < ((j:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  have hj : j ≤ n := Nat.cast_le.mp (le_of_mul_le_mul_right
    (hleft.trans (hw.2.trans_eq he.symm)) hh)
  refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hj), w-(j:ℝ)*h, ?_, ?_⟩⟩
  · exact ⟨sub_nonneg.mpr hleft, by linarith⟩
  · rw [step, add_sub_cancel]
    linarith [le_grid hj h (X ω)]

def mesh (u : ℝ) (k : ℕ) := u / (k:ℝ)^2

theorem mesh_pos (hu : 0 < u) {k : ℕ} (hk : 0 < k) : 0 < mesh u k := by
  unfold mesh
  positivity

theorem mesh_end {k : ℕ} (hk : 0 < k) (u : ℝ) : ((k^2:ℕ):ℝ)*mesh u k = u := by
  rw [mesh, Nat.cast_pow]
  field_simp

theorem mesh_tendsto (u : ℝ) : Tendsto (mesh u) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)

omit [MeasurableSpace Ω] in
theorem grid_tendsto (hu : 0 < u) {ω : Ω} (hb : BddAbove (X ω '' Set.Icc 0 u))
    (hr : ∀ w ∈ Set.Icc (0:ℝ) u, ContinuousWithinAt (X ω) (Set.Ici w) w) :
    Tendsto (fun k : ℕ => grid (k^2) (mesh u k) (X ω)) atTop (𝓝 (peak X u ω)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := (lt_csSup_iff hb
      ((Set.nonempty_Icc.mpr hu.le).image _)).mp hz
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (hr w hw) _ (sub_pos.mpr hw')
    filter_upwards [eventually_gt_atTop 0, (mesh_tendsto u).eventually (gt_mem_nhds hδ)]
      with k hk hδ'
    let r := mesh u k
    have hpos := mesh_pos hu hk
    let j := ⌈w/r⌉₊
    have hj : j ≤ k^2 :=
      Nat.ceil_le.mpr ((div_le_iff₀ hpos).mpr (hw.2.trans_eq (mesh_end hk u).symm))
    have hleft : w ≤ (j:ℝ)*r := (div_le_iff₀ hpos).mp (Nat.le_ceil _)
    have hright : (j:ℝ)*r < w+r := by
      have he := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
        (show 0 ≤ w/r from div_nonneg hw.1 hpos.le)) hpos
      rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at he
      exact he
    have hh : dist ((j:ℝ)*r) w < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hleft)]
      exact (sub_lt_iff_lt_add'.mpr hright).trans hδ'
    have hv := hd (Set.mem_Ici.mpr hleft) hh
    rw [Real.dist_eq, abs_lt] at hv
    exact lt_of_lt_of_le (by linarith) (le_grid hj r (X ω))
  · intro z hz
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact (grid_peak (mesh_pos hu hk).le (mesh_end hk u) hb).trans_lt hz

def budget (u M : ℝ) := u*M+(u/2+u*(u+u/2))*M

def meshCost (u M ε : ℝ) (k : ℕ) :=
  ((k:ℝ)^2+1)*Real.exp (-ε*k+budget u M)

theorem cost_tendsto (u M : ℝ) (hε : 0 < ε) : Tendsto (meshCost u M ε) atTop (𝓝 0) := by
  have h₂ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ)) ε hε
  have h₀ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 ε hε
  have hc := (((h₂.add h₀).mul_const (Real.exp (budget u M))).comp tendsto_natCast_atTop_atTop)
  simp only [Real.rpow_natCast, Real.rpow_zero, zero_add, zero_mul] at hc
  apply hc.congr
  intro k
  simp only [Function.comp_apply, meshCost, Real.exp_add]
  ring

theorem exponent_ineq {u M V τ ε p v r : ℝ} (hr : 0 < r) (hp : 1 ≤ p)
    (he : p^2*r = u) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hτ : |τ| ≤ M) (hV : 0 ≤ V) (hVM : V ≤ M) :
    -p*(ε - |τ| * r) + r*(p^2/2+p*(v+r/2))*V ≤ -ε*p + budget u M := by
  have hu : 0 ≤ u := hv.trans hvu
  have hM := hV.trans hVM
  have hp₀ := zero_le_one.trans hp
  have hpr : p*r ≤ u := by rw [← he]; gcongr; nlinarith
  have hru : r ≤ u := le_trans (le_mul_of_one_le_left hr.le hp) hpr
  have h₁ := mul_le_mul hpr hτ (abs_nonneg _) hu
  have h₂ := mul_le_mul hpr (add_le_add hvu (div_le_div_of_nonneg_right hru
    (show (0:ℝ) ≤ 2 by norm_num))) (by positivity) hu
  have h₃ : r*(p^2/2+p*(v+r/2)) ≤ u/2+u*(u+u/2) := by linarith
  have h₄ := mul_le_mul h₃ hVM hV (by positivity)
  unfold budget
  linarith

theorem row_grid_error (A : GraphArray) (i : ℕ) (H : DriverLaw μ B T c)
    (hu : 0 < u) (hτ : |linear A i| ≤ M) (hV : cubic A i ≤ M)
    (ε : ℝ) {k : ℕ} (hk : 0 < k) :
    (product μ (weight A i)).real {ω |
      ε < |peak (rowPath A B i) u ω - grid (k^2) (mesh u k) (rowPath A B i ω)|} ≤
      meshCost u M ε k := by
  let r := mesh u k
  let I := range (k^2+1)
  let ν := product μ (weight A i)
  let E (j : ℕ) := crosses (step (rowPath A B i) ((j:ℝ)*r)) ε r
  have Hd := driver_weight A i H
  have hr := mesh_pos hu hk
  have hb (ω : Ω × (ℕ → ℝ)) : BddAbove (rowPath A B i ω '' Set.Icc 0 u) :=
    prefix_upper Hd (weight_nonneg A i) _ _ _ _ _
  refine (measureReal_mono (grid_gap hr (mesh_end hk u) hb) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le I E).trans ?_)
  have hE (j : ℕ) (hj : j ∈ I) : ν.real (E j) ≤ Real.exp (-ε*k+budget u M) := by
    obtain ⟨hv, hvu⟩ := grid_time hr.le (mesh_end hk u) (Nat.le_of_lt_succ (mem_range.mp hj))
    refine (increment_bound Hd (weight_nonneg A i) hv hr.le (A.N i) (Nat.cast_pos.mpr hk)
      (linear A i) ε).trans (Real.exp_le_exp.mpr ?_)
    have he := mesh_end hk u
    rw [Nat.cast_pow] at he
    refine exponent_ineq hr (by exact_mod_cast hk) he hv hvu hτ
      (sum_nonneg fun _ _ => pow_nonneg (weight_nonneg _ _ _) _) ?_
    rw [weight_moment]
    exact hV
  refine (sum_le_sum hE).trans ?_
  simp [I, meshCost]

omit [MeasurableSpace Ω] in
theorem sum_right {ω : Ω} (hg : controlled c T ω) (hv : 0 ≤ v) :
    ContinuousWithinAt (jumpSum c T ω) (Set.Ici v) v := by
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  have he : ∀ᶠ k in atTop, scale k < ε/8 :=
    scale_sum.tendsto_atTop_zero.eventually (gt_mem_nhds (by positivity))
  obtain ⟨k, hk, he'⟩ := ((cut_uniform hg (v+1)).and he).exists
  have hr : ContinuousWithinAt (jumpPrefix c T (jumpCut c k) ω) (Set.Ici v) v :=
    jumps_right _ _ _ _
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp hr (ε/2) (by positivity)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, ?_⟩
  intro x hx hx'
  obtain ⟨hx₁, hxδ⟩ := lt_min_iff.mp hx'
  have hh := hd hx hxδ
  rw [Real.dist_eq, abs_lt] at hh hx₁
  rw [Real.dist_eq, abs_lt]
  have hv' := abs_le.mp (hk v ⟨hv, le_add_of_nonneg_right zero_le_one⟩)
  have hw' := abs_le.mp (hk x ⟨hv.trans hx, by linarith⟩)
  constructor <;> linarith

omit [IsProbabilityMeasure μ] in
theorem height_right (H : DriverLaw μ B T c) {ω : Ω} (hg : controlled c T ω)
    (τ κ : ℝ) (hv : 0 ≤ v) :
    ContinuousWithinAt (height B (jumpSum c T) τ κ ω) (Set.Ici v) v := by
  have hf : Continuous (fun t => Real.sqrt κ * B ω t + τ*t - κ*t^2/2) := by
    have := H.continuousB ω
    fun_prop
  exact (hf.continuousWithinAt.add (sum_right hg hv)).neg

end ProfileLaw

end Entrance
