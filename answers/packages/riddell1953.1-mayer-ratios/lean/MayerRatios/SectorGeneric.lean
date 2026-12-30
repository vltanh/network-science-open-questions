module

public import MayerRatios.SectorCert
public import MayerRatios.SectorSupport
public import MayerRatios.SectorOpen
public import MayerRatios.SectorPass

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Sector

def AllSectors (τ : Measure ℝ) :=
  ∀ ε M : ℝ, 0 < ε → 0 < M →
    ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, M < z.re ∧ 0 < z.im ∧ z.im < ε * z.re) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
        zerosAtLeast (gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L))) K (c*L)

lemma typical {E : Type} [TopologicalSpace E] (μ : E → Laws)
    (hm : Continuous μ) (ht : ∀ᶠ x in residual E, Thresholds 1 (law (μ x)))
    (hd : ∀ (U : Set E), IsOpen U → U.Nonempty → ∃ h : ℝ, 0 < h ∧
      ∃ f : ℝ → E, (∀ᶠ X : ℝ in atTop, f X ∈ U) ∧ Balanced h (fun X => law (μ (f X)))) :
    ∀ᶠ x in residual E, Thresholds 1 (law (μ x)) ∧ AllSectors (law (μ x)) := by
  have hb : ∀ᶠ x in residual E, ∀ n : ℕ,
      Test (law (μ x)) (1 / (n+1:ℝ)) (n+1:ℝ) := by
    refine eventually_countable_forall.mpr fun n =>
      residual_of_dense_open ((testOpen (by positivity : 0 < (n+1:ℝ))).preimage hm)
        (dense_iff_inter_open.mpr ?_)
    intro U ho hu
    obtain ⟨h,hh,f,hf,ha⟩ := hd U ho hu
    have he := passTest hh (by positivity : 0 < 1 / (n+1:ℝ))
      (by positivity : 0 < (n+1:ℝ)) ha
    obtain ⟨X,hX,hc⟩ := (hf.and he).exists
    exact ⟨f X,hX,hc⟩
  filter_upwards [ht,hb] with x ht' hb'
  refine ⟨ht',fun ε M he hm => ?_⟩
  have hg : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,hn'⟩ := ((hg.eventually (eventually_gt_atTop M)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const he)).exists
  obtain ⟨K,hK,hk,hc⟩ := fromTest ht' (by positivity) (by positivity) (hb' n)
  refine ⟨K,hK,fun z hz => ?_,hc⟩
  obtain ⟨h₁,h₂,h₃⟩ := hk z hz
  exact ⟨hn.trans h₁,h₂,h₃.trans (mul_lt_mul_of_pos_right hn' ((hm.trans hn).trans h₁))⟩

end Sector

open Sector

/-- In the weak topology a generic fixed law has zeros in every positive sector. -/
theorem genericSectors :
    ∀ᶠ μ : ProbabilityMeasure (Set.Icc (1:ℝ) 2) in residual _,
      let τ := Measure.map (fun x => x.val) (μ : Measure (Set.Icc (1:ℝ) 2))
      Thresholds 1 τ ∧ ∀ ε M : ℝ, 0 < ε → 0 < M →
        ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, M < z.re ∧ 0 < z.im ∧ z.im < ε * z.re) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
            zerosAtLeast (gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L))) K (c*L) := by
  apply typical (fun x : Laws => x) continuous_id typicalLaw
  intro U ho hu
  obtain ⟨h,hh,_,μ,hμ,hb⟩ := nearPair ho hu
  exact ⟨h,hh,μ,hμ.mono fun _ h => h.1,hb⟩

end
end MayerRatios
