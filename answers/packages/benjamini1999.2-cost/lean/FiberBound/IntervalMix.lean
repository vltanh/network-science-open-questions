module

public import FiberBound.IntervalEndpoint

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound.Interval

open MeasureTheory Renewal

variable {G V Ω Y : Type} [Group G] {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

section

variable [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω} {ν : Measure Y}
variable {ξ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
variable {B : Ω → V → V → Prop} {D : Y → V → V → Prop} {E : Set ℝ}

lemma average (hE : MeasurableSet E) (f : Ω → ℝ) (g : Y → ℝ)
    (hf : Integrable f μ) (hg : Integrable g ν) :
    (∫ z : (Ω × Y) × ℝ, if z.2 ∈ E then g z.1.2 else f z.1.1 ∂(μ.prod ν).prod ξ) =
      (1-ξ.real E)*(∫ ω, f ω ∂μ) + ξ.real E*(∫ y, g y ∂ν) := by
  let h (p : Ω × Y) := g p.2 - f p.1
  have hi : Integrable (E.indicator (1 : ℝ → ℝ)) ξ := (integrable_const _).indicator hE
  have hh : Integrable h (μ.prod ν) := (hg.comp_snd μ).sub (hf.comp_fst ν)
  have eq (z : (Ω × Y) × ℝ) : (if z.2 ∈ E then g z.1.2 else f z.1.1) =
      f z.1.1 + h z.1 * E.indicator 1 z.2 := by
    by_cases hz : z.2 ∈ E <;> simp [hz,h]
  simp_rw [eq]
  rw [integral_add ((hf.comp_fst ν).comp_fst ξ) (hh.mul_prod hi),
    integral_fun_fst (fun z : Ω × Y => f z.1),integral_prod_mul,integral_indicator_one hE]
  unfold h
  rw [integral_sub (hg.comp_snd μ) (hf.comp_fst ν),integral_fun_fst f,integral_fun_snd g]
  simp only [probReal_univ,one_smul]
  ring

def select (B : Ω → V → V → Prop) (D : Y → V → V → Prop) (E : Set ℝ) (z : (Ω × Y) × ℝ) :=
  if z.2 ∈ E then D z.1.2 else B z.1.1

lemma select_law (hB : Law R e μ B) (hD : Law R e ν D) (hE : MeasurableSet E) :
    Law R e ((μ.prod ν).prod ξ) (select B D E) := by
  refine ⟨fun z v w => ?_,fun v w => ?_,fun g => ?_⟩
  · unfold select
    split
    · exact hD.bonds _ _ _
    · exact hB.bonds _ _ _
  · have eq : (fun z => select B D E z v w) = fun z : (Ω × Y) × ℝ =>
        if z.2 ∈ E then D z.1.2 v w else B z.1.1 v w := by
      funext z
      unfold select
      split <;> rfl
    apply measurableSet_setOfPred.mpr
    rw [eq]
    exact Measurable.ite (hE.preimage measurable_snd)
      ((measurableSet_setOfPred.mp (hD.measurable _ _)).comp (measurable_snd.comp measurable_fst))
      ((measurableSet_setOfPred.mp (hB.measurable _ _)).comp (measurable_fst.comp measurable_fst))
  · obtain ⟨τ,hτ,hb⟩ := hB.shift g
    obtain ⟨σ,hσ,hd⟩ := hD.shift g
    refine ⟨(τ.prodCongr σ).prodCongr (MeasurableEquiv.refl ℝ),
      (hτ.prod hσ).prod (MeasurePreserving.id ξ),?_⟩
    intro z v w
    change select B D E ((τ z.1.1,σ z.1.2),z.2) (move e g v) (move e g w) ↔ _
    unfold select
    dsimp only
    split
    · exact hd _ _ _
    · exact hb _ _ _

lemma select_mass [Countable V] (hB : Law R e μ B) (hD : Law R e ν D) (hE : MeasurableSet E) :
    ((μ.prod ν).prod ξ).real {z | marked (select B D E z) (e 1)} =
      (1-ξ.real E)*μ.real {ω | marked (B ω) (e 1)} + ξ.real E*ν.real {y | marked (D y) (e 1)} := by
  let F := {ω | marked (B ω) (e 1)}
  let H := {y | marked (D y) (e 1)}
  let J := {z | marked (select B D E z) (e 1)}
  have hf : MeasurableSet F := measurableSet_setOfPred.mpr (hB.mark_measurable _)
  have hh : MeasurableSet H := measurableSet_setOfPred.mpr (hD.mark_measurable _)
  have hj : MeasurableSet J := measurableSet_setOfPred.mpr
    ((select_law (ξ := ξ) hB hD hE).mark_measurable _)
  have eq (z : (Ω × Y) × ℝ) : J.indicator (1 : (Ω × Y) × ℝ → ℝ) z =
      if z.2 ∈ E then H.indicator 1 z.1.2 else F.indicator 1 z.1.1 := by
    by_cases hz : z.2 ∈ E <;> simp [J,H,F,Set.indicator,select,hz]
  rw [←integral_indicator_one hj,←integral_indicator_one hf,←integral_indicator_one hh]
  simp_rw [eq]
  exact average hE _ _ ((integrable_const _).indicator hf) ((integrable_const _).indicator hh)

end

/-- A global random choice between laws interpolates both expectations. -/
lemma mix [Countable V] {x y α β p : ℝ} (hx : x ∈ rootScores R e S α)
    (hy : y ∈ rootScores R e S β) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (1-p)*x+p*y ∈ rootScores R e S ((1-p)*α+p*β) := by
  obtain ⟨Ω,m,μ,B,hμ,hb,hm,hs,rfl,rfl⟩ := hx
  obtain ⟨Y,n,ν,D,hν,hd,hn,ht,rfl,rfl⟩ := hy
  obtain ⟨ξ,E,hξ,hE,hp⟩ := coin hp hp'
  have hB : Law R e μ B := ⟨hb,hm,hs⟩
  have hD : Law R e ν D := ⟨hd,hn,ht⟩
  have h := select_law (ξ := ξ) hB hD hE
  refine ⟨_,_,_,_,inferInstance,h.bonds,h.measurable,h.shift,?_,?_⟩
  · rw [←hp]
    exact (select_mass hB hD hE).symm
  · have eq (z : (Ω × Y) × ℝ) : degree e S (select B D E z) =
        if z.2 ∈ E then degree e S (D z.1.2) else degree e S (B z.1.1) := by
      unfold select
      split <;> rfl
    change (1-p)*(∫ ω, degree e S (B ω) ∂μ) + p*(∫ y, degree e S (D y) ∂ν) =
      ∫ z, degree e S (select B D E z) ∂(μ.prod ν).prod ξ
    simp_rw [eq]
    rw [average hE _ _ (degree_int hm e S) (degree_int hn e S),hp]

lemma zero [Countable V] (R : V → V → Prop) (e : G ≃ V) (S : Finset G) :
    (0:ℝ) ∈ rootScores R e S 0 := by
  rw [zeroProfile]
  refine ⟨ℝ,inferInstance,Measure.dirac 0,fun _ _ _ => False,inferInstance,
    fun _ => ⟨fun _ _ => False.elim,?_⟩,fun _ _ => measurableSet_setOfPred.mpr measurable_const,
    fun _ => ⟨MeasurableEquiv.refl _,MeasurePreserving.id _,fun _ _ _ => Iff.rfl⟩,?_⟩
  · intro v
    refine (Set.finite_singleton v).subset fun w hw => ?_
    rcases hw.cases_head with h|⟨_,h,_⟩
    · exact h.symm
    · exact h.elim
  · simp

lemma lower_mem [Countable V] [Infinite V] (he : cayley R e S)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) : 2*θ ∈ rootScores R e S θ := by
  simpa [mul_comm θ (2:ℝ)] using mix (zero R e S) (endpoint he) hθ hθ'

lemma between [Countable V] {x y θ z : ℝ} (hx : x ∈ rootScores R e S θ)
    (hy : y ∈ rootScores R e S θ) (h : x ≤ z) (h' : z < y) : z ∈ rootScores R e S θ := by
  let p := (z-x)/(y-x)
  have hxy : 0 < y-x := sub_pos.mpr (h.trans_lt h')
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr h) hxy.le
  have hp' : p ≤ 1 := (div_le_one hxy).mpr (by linarith)
  have heq : (1-p)*x + p*y = z := by
    rw [show (1-p)*x + p*y = x + p*(y-x) by ring]
    unfold p
    rw [div_mul_cancel₀ _ hxy.ne']
    ring
  simpa only [heq,show (1-p)*θ+p*θ = θ by ring] using mix hx hy hp hp'

end FiberBound.Interval
