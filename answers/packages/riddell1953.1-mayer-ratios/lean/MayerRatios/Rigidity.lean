module

public import MayerRatios.Neighborhood
public import MayerRatios.RodRate

@[expose] public section

namespace MayerRatios.Shape

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open ShiftRoot

variable {d : ℕ} {f : Space d → ℝ} {i : Fin d}

lemma levels (i : Fin d) (r : ℝ) : ∀ᵐ x : Space d ∂volume, x i ≠ r :=
  compl_mem_ae_iff.2
    (Measure.pi_hyperplane (α := fun _ : Fin d => ℝ) (fun _ => volume) i r)

lemma slab (hf : Repulsive f) (hu : rooted f 2 = 9/8)
    {x : Space d} (h : good i f x) (w : Space d) (hw : 0 ≤ w) (hi : w i = x i) :
    (∏ j, w j) ≤ mass f / 2 := by
  have hh : volume.real (Set.Icc 0 w) = ∏ j, w j := by
    simp [Measure.real,Real.volume_Icc_pi_toReal hw]
  rw [← hh,← integral_indicator_one measurableSet_Icc,← half_mass hf i]
  refine integral_mono_ae ((integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_ne_top)) (half_int hf i) ?_
  filter_upwards [strip hf hu h,levels i 0,levels i (x i)] with y hy h₀ h₁
  change (Set.Icc 0 w).indicator (fun _ => (1:ℝ)) y ≤ _
  by_cases hm : y ∈ Set.Icc 0 w
  · have hp := lt_of_le_of_ne (show 0 ≤ y i from hm.1 i) h₀.symm
    have hq := lt_of_le_of_ne ((hm.2 i).trans_eq hi) h₁
    rw [Set.indicator_of_mem hm,half,ite_eq_left hp,hy ⟨hp,hq⟩]
  rw [Set.indicator_of_notMem hm,half]
  split
  · exact hf.nonneg _
  exact le_rfl

lemma height (hf : Repulsive f) (hu : rooted f 2 = 9/8)
    {x : Space d} (h : good i f x) (hp : 0 < x i) : x i ≤ mass f / 2 := by
  let w := fun j => if i = j then x i else 1
  have hw : 0 ≤ w := by
    intro j
    dsimp [w]
    split <;> positivity
  simpa [w] using slab hf hu h w hw (by simp [w])

lemma line (i : Fin d) (hf : Repulsive f) (hu : rooted f 2 = 9/8) : d = 1 := by
  obtain ⟨x,hx,hgood⟩ := choose_good (lit_pos i hf) (good_ae i hf hu)
  have hp := hx.1
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  by_contra h
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin d) by rw [Fintype.card_fin]; omega) i
  let l := mass f / 2 / x i + 1
  have hl : 0 < l := by
    have : 0 < mass f := hf.pos
    exact add_pos (div_pos (half_pos this) hp) zero_lt_one
  let w := fun k => (if i = k then x i else 1)*(if j = k then l else 1)
  have hw : 0 ≤ w := by
    intro k
    dsimp [w]
    split <;> split <;> positivity
  have hb := slab hf hu (hgood hx) w hw (by simp [w,hj])
  simp only [w,prod_mul_distrib,prod_ite_eq,mem_univ,ite_true] at hb
  dsimp [l] at hb
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at hb
  linarith

lemma bounded (i : Fin d) (hf : Repulsive f) (hu : rooted f 2 = 9/8) :
    ∀ᵐ x ∂volume, 0 < f x → |x i| < mass f / 2 := by
  have ht : ∀ᵐ x ∂volume, 0 < f x → x i < mass f / 2 := by
    filter_upwards [good_ae i hf hu,levels i (mass f/2)] with x hx he h
    by_cases hp : 0 < x i
    · exact lt_of_le_of_ne (height hf hu (hx ⟨hp,h⟩) hp) he
    exact (not_lt.mp hp).trans_lt (half_pos hf.pos)
  filter_upwards [ht,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae ht] with x hx hh h
  have hk := hh ((hf.even x).symm ▸ h)
  rw [Pi.neg_apply,neg_lt] at hk
  exact abs_lt.mpr ⟨hk,hx h⟩


lemma equality {f : Space 1 → ℝ} (hf : Repulsive f) (hu : rooted f 2 = 9/8) :
    f =ᵐ[volume] rods (mass f / 2) := by
  have hp : 0 < mass f := hf.pos
  obtain ⟨hr,he⟩ := rods_law (half_pos hp)
  have hm : f ≤ᵐ[volume] rods (mass f / 2) := by
    filter_upwards [bounded 0 hf hu] with x hx
    rcases (hf.nonneg x).eq_or_lt with h|h
    · rw [← h]
      exact hr.nonneg _
    rw [rods,ite_eq_left (hx h)]
    exact hf.le_one _
  have hz : (∫ x, rods (mass f / 2) x - f x) = 0 := by
    rw [integral_sub hr.integrable hf.integrable]
    change mass (rods (mass f / 2)) - mass f = 0
    linarith
  have h := (integral_eq_zero_iff_of_nonneg_ae
    (hm.mono fun _ h => sub_nonneg.mpr h) (hr.integrable.sub hf.integrable)).mp hz
  filter_upwards [h] with x hx using (sub_eq_zero.mp hx).symm

end
end MayerRatios.Shape

namespace MayerRatios

open MeasureTheory

/-- Equality in the triangle bound forces an interval, up to null sets. -/
theorem triangleRigidity {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (hu : rooted f 2 = 9/8) :
    d = 1 ∧ ∀ i : Fin d, ∀ᵐ x ∂volume,
      f x = if |x i| < mass f / 2 then (1:ℝ) else 0 := by
  have he := Shape.line ⟨0,hd⟩ hf hu
  subst d
  refine ⟨rfl,fun i => ?_⟩
  rw [Subsingleton.elim i 0]
  exact Shape.equality hf hu

end MayerRatios
