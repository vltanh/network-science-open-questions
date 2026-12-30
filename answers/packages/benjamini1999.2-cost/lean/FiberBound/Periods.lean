module

public import FiberBound.Transport
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory
open scoped ENNReal

/-- Equation (18) `eq:periodicInvariant`.
Periodic means are invariant finite-cell means. -/
theorem periodicInvariant {H : Type} {G : Type} [Group G] (e : G ≃ Vertex H) :
    periodicMeans e ⊆ invariantMeans e := by
  intro d hd
  obtain ⟨Ω, f, C, hΩ, hc, ht, rfl⟩ := hd
  let m : MeasurableSpace Ω := ⊤
  let i : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let z : ℝ≥0∞ := (Fintype.card Ω : ℝ≥0∞)⁻¹
  refine ⟨Ω, m, z • Measure.count, C, ⟨?_⟩, hc,
    (fun _ _ => MeasurableSpace.measurableSet_top), ?_, ?_⟩
  · have he : (Measure.count : Measure Ω) Set.univ = Fintype.card Ω := by
      simp
    rw [smul_apply, he, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (Fintype.card_pos (α:=Ω)).ne')
      (ENNReal.natCast_ne_top _)
  · intro g
    obtain ⟨τ,hτ⟩ := ht g
    let t : Ω ≃ᵐ Ω := ⟨τ,measurable_of_countable _,measurable_of_countable _⟩
    refine ⟨t, MeasurePreserving.smul_measure ?_ z, hτ⟩
    refine ⟨t.measurable, Measure.ext ?_⟩
    intro s hs
    rw [Measure.map_apply t.measurable hs, Measure.count_apply (t.measurable hs),
      Measure.count_apply hs, Set.encard_preimage_of_bijective t.bijective]
  · rw [integral_smul_measure,integral_count,smul_eq_mul,div_eq_inv_mul]
    simp [z,inside]

variable {H : Type} {G : Type} [Group G] {Ω : Type}

def chart (e : G ≃ Vertex H) (a : H) := move e (e.symm (1,a))

lemma chart_root (e : G ≃ Vertex H) (a : H) : chart e a (e 1) = (1,a) := by
  simp [chart,move_apply]

/-- Right multiplication permutes the cosets of the group of tree translations. -/
def quotientMove (e : G ≃ Vertex H) (g : G) (a : H) :=
  (e (e.symm (1,a) * g⁻¹)).2

lemma chart_move {e : G ≃ Vertex H} {S : Finset G} (he : presentation e S)
    (g : G) (a : H) : ∃ x, ∀ v, chart e (quotientMove e g a) (move e g v) =
      shift x (chart e a v) := by
  let w := e (e.symm (1,a) * g⁻¹)
  obtain ⟨p,hp⟩ := he.2.2.2.2 w.1
  have hpe : p * e.symm (1,w.2) = e.symm (1,a)*g⁻¹ := by
    apply e.injective
    change move e p (1,w.2) = w
    rw [hp, shift_apply]
    simp
  refine ⟨w.1⁻¹, fun v => ?_⟩
  apply (shift w.1).injective
  have hc : ∀ z : Vertex H, shift w.1 (shift w.1⁻¹ z) = z := by simp
  rw [hc,← hp]
  unfold chart quotientMove
  change move e p (move e (e.symm (1,w.2)) (move e g v)) = _
  rw [move_mul e p, hpe,move_mul]
  simp [mul_assoc]

lemma quotientMove_inverse {e : G ≃ Vertex H} {S : Finset G}
    (he : presentation e S) (g : G) (a : H) :
    quotientMove e g⁻¹ (quotientMove e g a) = a := by
  obtain ⟨x,hx⟩ := chart_move he g a
  obtain ⟨y,hy⟩ := chart_move he g⁻¹ (quotientMove e g a)
  have hh := congrArg Prod.snd (hy (move e g (e 1)))
  simpa [hx,chart_root] using hh

def pullCells (p : Equiv.Perm (Vertex H)) (c : Vertex H → Finset (Vertex H))
    (v : Vertex H) := (c (p v)).map p.symm.toEmbedding

lemma pullCells_valid (p : Equiv.Perm (Vertex H)) {c : Vertex H → Finset (Vertex H)}
    (hc : cells c) : cells (pullCells p c) := by
  simp only [cells,pullCells,mem_map_equiv,Equiv.symm_symm]
  exact ⟨fun v => hc.1 _, fun v w h => by rw [hc.2 _ _ h]⟩

lemma liftPeriodic [Fintype H] [Nonempty H] [Fintype Ω] [Nonempty Ω]
    {e : G ≃ Vertex H} {S : Finset G} (he : presentation e S)
    (C : Ω → Vertex H → Finset (Vertex H)) (hc : ∀ ω, cells (C ω))
    (ht : ∀ x, ∃ τ : Equiv.Perm Ω, ∀ ω v,
      C (τ ω) (shift x v) = (C ω v).map (shift x).toEmbedding) :
    (∑ ω, ∑ a : H, inside (C ω (1,a)) (1,a)) /
      ((Fintype.card H : ℝ) * Fintype.card Ω) ∈ periodicMeans e := by
  let D := fun pair : H × Ω => pullCells (chart e pair.1) (C pair.2)
  refine ⟨H × Ω, inferInstance, D, inferInstance,
    (fun p => pullCells_valid _ (hc p.2)), ?_, ?_⟩
  · intro g
    let ρ : Equiv.Perm H := ⟨quotientMove e g,quotientMove e g⁻¹,quotientMove_inverse he g,
      by simpa [Function.RightInverse,Function.LeftInverse] using quotientMove_inverse he g⁻¹⟩
    choose x hx using chart_move he g
    choose τ hτ using ht
    refine ⟨Equiv.prodShear ρ (fun a => τ (x a)), ?_⟩
    rintro ⟨a,ω⟩ v
    change (C (τ (x a) ω) (chart e (quotientMove e g a) (move e g v))).map
      (chart e (quotientMove e g a)).symm.toEmbedding = _
    rw [hx,hτ,map_map]
    unfold D pullCells
    rw [map_map]
    congr 1
    refine Function.Embedding.ext fun z => ?_
    change (chart e (quotientMove e g a)).symm (shift (x a) z) = _
    have hz := hx a ((chart e a).symm z)
    rw [Equiv.apply_symm_apply] at hz
    rw [← hz,Equiv.symm_apply_apply]
    rfl
  · rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,sum_comm]
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun ω _ => ?_
    change _ = inside ((C ω (chart e a (e 1))).map (chart e a).symm.toEmbedding) (e 1)
    have h := inside_equiv (chart e a) (he.linked_move _)
      (pullCells (chart e a) (C ω) (e 1)) (e 1)
    have hmap (K : Finset (Vertex H)) :
        (K.map (chart e a).symm.toEmbedding).map (chart e a).toEmbedding = K := by
      ext v
      simp only [mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    unfold pullCells at h
    rw [hmap,chart_root] at h
    simpa [chart_root] using h

end FiberBound
