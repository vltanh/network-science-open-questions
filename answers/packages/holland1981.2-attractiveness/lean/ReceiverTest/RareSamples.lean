module

public import ReceiverTest.RareFactorial
public import ReceiverTest.RareFilter

@[expose] public section

namespace ReceiverTest.Rare

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

open Matching

lemma aggregate_prob (R : CellRows) [∀ n, IsProbabilityMeasure (R n)] (n : ℕ) :
    IsProbabilityMeasure (aggregate R n) := map_probability (R n) _

attribute [local instance] aggregate_prob

abbrev Samples (k : ℕ → ℕ) := Sigma (fun i => Row (k i))

abbrev Cells (k : ℕ → ℕ) := Sigma (fun i => CellRow (k i))

abbrev rows (R : CellRows) [∀ n, IsProbabilityMeasure (R n)] (k : ℕ → ℕ) :=
  whp (fun i => aggregate R (k i))

abbrev cells (R : CellRows) [∀ n, IsProbabilityMeasure (R n)] (k : ℕ → ℕ) :=
  whp (fun i => R (k i))

variable {x : Odds} {b : ℕ → ℝ} {R : CellRows} [∀ n, IsProbabilityMeasure (R n)]
    {k : ℕ → ℕ} {a : ℝ}

lemma collect (p : (i : ℕ) → Row (k i) → Prop) :
    (∀ᶠ w in rows R k, p w.1 w.2) ↔
      ∀ᶠ w in cells R k, p w.1 (w.2.1,colSums w.2.2) :=
  high_map (fun i => R (k i)) (fun i => aggregate R (k i)) (fun _ ω => (ω.1,colSums ω.2)) (fun _ => measurable_of_countable _)
    (fun _ => rfl) p

lemma degree_small (hc : comparable x b) (hk : Tendsto k atTop atTop)
    (hh : Tendsto (fun i => k i * degree x (k i)^2) atTop (𝓝 a)) :
    Tendsto (fun i => degree x (k i)) atTop (𝓝 0) := by
  have h := (hh.div_atTop (tendsto_natCast_atTop_atTop.comp hk)).sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
  have hp : 0 < (k i : ℝ) := by positivity
  simp only [Function.comp_apply,mul_div_cancel_left₀ _ hp.ne',Real.sqrt_sq (degree_pos hc hi).le]

lemma cell_small (hr : cellBounds x b R) (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0)) :
    ∀ᶠ w in cells R k, cellError w.2 < 1 := by
  obtain ⟨C,hC,h⟩ := hr.2.2
  have ht := (hd.add (hd.pow 2)).const_mul C
  norm_num at ht
  have he : Tendsto (fun w : Cells k => cellError w.2) (cells R k) (𝓝 0) := by
    apply small_nonneg (fun i => R (k i)) (fun _ => cellError)
      (Eventually.of_forall fun i => ⟨(h (k i)).1,mismatch_nonneg⟩)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => integral_nonneg mismatch_nonneg) (fun i => (h (k i)).2)
  have hh := he.eventually (gt_mem_nhds (show (0:ℝ) < 1 from one_pos))
  exact hh

lemma column_exact (hr : cellBounds x b R) (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0)) :
    ∀ᶠ w in rows R k, columnTotals w.2.1 = w.2.2 := by
  apply (collect (fun _ ω => columnTotals ω.1 = ω.2)).mpr
  exact (cell_small hr hd).mono fun _ h => column_equal h

lemma no_mutual (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0)) :
    ∀ᶠ w in rows R k, mutualCount w.2.1 = 0 := by
  apply (collect (fun _ ω => mutualCount ω.1 = 0)).mpr
  have hm := mutual_mean x b R hc hr.1
  obtain ⟨c,C,hc,hC,h⟩ := hc
  have ht := (hd.pow 2).const_mul C
  norm_num at ht
  have he : Tendsto (fun w : Cells k => mutualCount w.2.1) (cells R k) (𝓝 0) := by
    apply small_nonneg (fun i => R (k i)) (fun _ ω => mutualCount ω.1)
      (Eventually.of_forall fun i => ⟨(hm (k i)).1,fun _ => mutual_nonneg _⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => integral_nonneg fun _ => mutual_nonneg _) ?_
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
    exact (hm (k i)).2.trans (mul_le_mul_of_nonneg_right (h _ hi).2.2.2.1 (sq_nonneg _))
  exact (he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono
    fun _ hh => mutual_empty hh

omit [∀ n, IsProbabilityMeasure (R n)] in
lemma pair_controls (hc : comparable x b) (hr : cellBounds x b R) :
    ∃ B : ℝ, ∀ n : ℕ, 0 < n → Integrable (fun ω => pairs ω.2) (R n) ∧
      (∫ ω, pairs ω.2 ∂R n) ≤ B*(n*degree x n^2) := by
  have hx := params hc
  obtain ⟨c,C,_,_,h⟩ := hc
  refine ⟨(C+1)^2,fun n hn => ?_⟩
  have hp : 0 < (n:ℝ) := by positivity
  have hb (i : Fin n) : n*x n i + (∑ j, x n j) ≤ (C+1)*degree x n := by
    have hu := mul_le_mul_of_nonneg_left ((h n hn).2.2.2.2 i).2 hp.le
    change n*x n i ≤ n*(C*(degree x n/n)) at hu
    rw [mul_left_comm,mul_div_cancel₀ _ hp.ne'] at hu
    change n*x n i + degree x n ≤ _
    linarith
  obtain ⟨hi,he⟩ := pairs_moment (R n) (x n) (fun j => (hx n j).1) (hr.2.1 n) hb
  exact ⟨hi,he.trans_eq (by ring)⟩

lemma matching (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun i => k i * degree x (k i)^2) atTop (𝓝 0)) :
    ∀ᶠ w in rows R k, incidenceExcess w.2.1 = 0 := by
  apply (collect (fun _ ω => incidenceExcess ω.1 = 0)).mpr
  obtain ⟨B,hB⟩ := pair_controls hc hr
  have hp := hk.eventually (eventually_gt_atTop 0)
  have ht' := ht.const_mul B
  rw [mul_zero] at ht'
  have he : Tendsto (fun w : Cells k => pairs w.2.2) (cells R k) (𝓝 0) := by
    apply small_nonneg (fun i => R (k i)) (fun _ ω => pairs ω.2)
    · filter_upwards [hp] with i hi
      exact ⟨(hB _ hi).1,fun _ => pairs_nonneg _⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      (Eventually.of_forall fun _ => integral_nonneg fun _ => pairs_nonneg _) ?_
    filter_upwards [hp] with i hi
    exact (hB _ hi).2
  filter_upwards [cell_small hr (degree_small hc hk ht),
    he.eventually (gt_mem_nhds one_pos)] with w h₁ h₂
  exact (incidence_equal h₁).trans (pairs_zero _ h₂)

lemma pair_ratio (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0)) :
    Tendsto (fun w : Cells k => pairs w.2.2 / (k w.1 * degree x (k w.1)))
      (cells R k) (𝓝 0) := by
  obtain ⟨B,hB⟩ := pair_controls hc hr
  have hp := hk.eventually (eventually_gt_atTop 0)
  have ht := hd.const_mul B
  rw [mul_zero] at ht
  apply small_nonneg (fun i => R (k i)) (fun i ω => pairs ω.2 / (k i * degree x (k i)))
  · filter_upwards [hp] with i hi
    have he : 0 < degree x (k i) := degree_pos hc hi
    exact ⟨(hB _ hi).1.div_const _,fun _ => div_nonneg (pairs_nonneg _) (by positivity)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hp] with i hi
    have he : 0 < degree x (k i) := degree_pos hc hi
    exact integral_nonneg fun _ => div_nonneg (pairs_nonneg _) (by positivity)
  filter_upwards [hp] with i hi
  have he : 0 < degree x (k i) := degree_pos hc hi
  rw [integral_div]
  refine (div_le_div_of_nonneg_right (hB _ hi).2 (by positivity)).trans_eq ?_
  field_simp

lemma incidence_ratio (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0)) :
    Tendsto (fun w : Samples k => incidenceExcess w.2.1 / (k w.1 * degree x (k w.1)))
      (rows R k) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  apply (collect (fun i ω =>
    dist (incidenceExcess ω.1 / (k i * degree x (k i))) 0 < ε)).mpr
  filter_upwards [cell_small hr hd,Metric.tendsto_nhds.mp (pair_ratio hc hr hk hd) ε hε]
    with w he hs
  simp only [incidence_equal he]
  exact hs

end

end ReceiverTest.Rare
