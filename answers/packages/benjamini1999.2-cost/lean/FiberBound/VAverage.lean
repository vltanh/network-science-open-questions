module

public import FiberBound.VPhase
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Period

open MeasureTheory
open scoped ENNReal

variable {T H G : Type} [Group T] [Group G] {Ω : Type}
variable {R : (T × H) → (T × H) → Prop}

/-- Uniform distribution on a finite list closed under the translations. -/
def lists (R : (T × H) → (T × H) → Prop) (e : G ≃ T × H) : Set ℝ :=
  {b | ∃ (Ω : Type) (_f : Fintype Ω) (C : Ω → (T × H) → Finset (T × H)),
    Nonempty Ω ∧ (∀ ω, cells (C ω)) ∧
    (∀ g : G, ∃ τ : Equiv.Perm Ω, ∀ ω v,
      C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    b = (∑ ω, induced R (C ω (e 1)) (e 1)) / Fintype.card Ω}

omit [Group T] in
lemma lists_sub (e : G ≃ T × H) : lists R e ⊆ lawScores R e := by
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
    simp [z]

def chart (e : G ≃ T × H) (a : H) := move e (e.symm (1,a))

lemma chart_root (e : G ≃ T × H) (a : H) : chart e a (e 1) = (1,a) := by
  simp [chart,move_apply]

/-- Right multiplication permutes the cosets of the group of tree translations. -/
def quotientMove (e : G ≃ T × H) (g : G) (a : H) :=
  (e (e.symm (1,a) * g⁻¹)).2

lemma chart_move {e : G ≃ T × H} {S : Finset G} (he : cayley R e S ∧ ∀ x : T, ∃ g, move e g = shift x)
    (g : G) (a : H) : ∃ x, ∀ v, chart e (quotientMove e g a) (move e g v) =
      shift x (chart e a v) := by
  let w := e (e.symm (1,a) * g⁻¹)
  obtain ⟨p,hp⟩ := he.2 w.1
  have hpe : p * e.symm (1,w.2) = e.symm (1,a)*g⁻¹ := by
    apply e.injective
    change move e p (1,w.2) = w
    rw [hp, shift_apply]
    simp
  refine ⟨w.1⁻¹, fun v => ?_⟩
  apply (shift w.1).injective
  have hc : ∀ z : T × H, shift w.1 (shift w.1⁻¹ z) = z := by simp
  rw [hc,← hp]
  unfold chart quotientMove
  change move e p (move e (e.symm (1,w.2)) (move e g v)) = _
  rw [move_mul e p, hpe,move_mul]
  simp [mul_assoc]

lemma quotientMove_inverse {e : G ≃ T × H} {S : Finset G}
    (he : cayley R e S ∧ ∀ x : T, ∃ g, move e g = shift x) (g : G) (a : H) :
    quotientMove e g⁻¹ (quotientMove e g a) = a := by
  obtain ⟨x,hx⟩ := chart_move he g a
  obtain ⟨y,hy⟩ := chart_move he g⁻¹ (quotientMove e g a)
  have hh := congrArg Prod.snd (hy (move e g (e 1)))
  simpa [hx,chart_root] using hh

def pullCells (p : Equiv.Perm (T × H)) (c : (T × H) → Finset (T × H))
    (v : T × H) := (c (p v)).map p.symm.toEmbedding

omit [Group T] in
lemma pullCells_valid (p : Equiv.Perm (T × H)) {c : (T × H) → Finset (T × H)}
    (hc : cells c) : cells (pullCells p c) := by
  simp only [cells,pullCells,mem_map_equiv,Equiv.symm_symm]
  exact ⟨fun v => hc.1 _, fun v w h => by rw [hc.2 _ _ h]⟩

lemma induce
    {e : G ≃ T × H} {S : Finset G} (he : cayley R e S ∧ ∀ x : T, ∃ g, move e g = shift x)
    (C : Ω → (T × H) → Finset (T × H))
    (ht : ∀ x, ∃ τ : Equiv.Perm Ω, ∀ ω v,
      C (τ ω) (shift x v) = (C ω v).map (shift x).toEmbedding) :
    let D := fun pair : H × Ω => pullCells (chart e pair.1) (C pair.2)
    ∀ g, ∃ τ : Equiv.Perm (H × Ω), ∀ a v,
      D (τ a) (move e g v) = (D a v).map (move e g).toEmbedding := by
  intro D g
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

lemma liftPeriodic [Fintype H] [Nonempty H] [Fintype Ω] [Nonempty Ω]
    {e : G ≃ T × H} {S : Finset G} (he : cayley R e S ∧ ∀ x : T, ∃ g, move e g = shift x)
    (C : Ω → (T × H) → Finset (T × H)) (hc : ∀ ω, cells (C ω))
    (ht : ∀ x, ∃ τ : Equiv.Perm Ω, ∀ ω v,
      C (τ ω) (shift x v) = (C ω v).map (shift x).toEmbedding) :
    (∑ ω, ∑ a : H, induced R (C ω (1,a)) (1,a)) /
      ((Fintype.card H : ℝ) * Fintype.card Ω) ∈ lists R e := by
  let D := fun pair : H × Ω => pullCells (chart e pair.1) (C pair.2)
  refine ⟨H × Ω, inferInstance, D, inferInstance,
    (fun p => pullCells_valid _ (hc p.2)), induce he C ht, ?_⟩
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,sum_comm]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun ω _ => ?_
  change _ = induced R ((C ω (chart e a (e 1))).map (chart e a).symm.toEmbedding) (e 1)
  have h := induced_map (chart e a) (he.1.move_iff _)
    (pullCells (chart e a) (C ω) (e 1)) (e 1)
  have hmap (K : Finset (T × H)) :
      (K.map (chart e a).symm.toEmbedding).map (chart e a).toEmbedding = K := by
    ext v
    simp only [mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  unfold pullCells at h
  rw [hmap,chart_root] at h
  simpa [chart_root] using h

end Period

end Virtual

end FiberBound
