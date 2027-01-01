module

public import CliqueSubdivisions.ExpClockGaps

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Arrival.Exponential

open MeasureTheory ProbabilityTheory

attribute [local instance] unitProbability

def shift (d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1,if p.1 = d then p.2+1 else p.2)

def rest (d : ℕ) (ω : Ω) : Ω := fun p => ω (shift d p)

def push (d : ℕ) (x : ℝ) (ω : Ω) : Ω := fun p =>
  if p.1 = d then if p.2 = 0 then x else gap d (p.2-1) ω else ω p

lemma shift_inj (d : ℕ) : Function.Injective (shift d) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp only [shift,Prod.mk.injEq] at h ⊢
  obtain ⟨rfl,h⟩ := h
  exact ⟨rfl,by split at h <;> omega⟩

lemma shift_skip (d : ℕ) (p : ℕ × ℕ) : shift d p ≠ (d,0) := by
  rintro h
  simp only [shift,Prod.mk.injEq] at h
  simp [h.1] at h

lemma rest_measurable (d : ℕ) : Measurable (rest d) :=
  by unfold rest; fun_prop

lemma push_measurable (d : ℕ) : Measurable (fun p : ℝ × Ω => push d p.1 p.2) := by
  apply Measurable.of_eval
  rintro ⟨i,j⟩
  by_cases hi : i = d
  · by_cases hj : j = 0
    · simp [push,hi,hj]
      exact measurable_fst
    · simp only [push,hi,hj,↓reduceIte,gap]
      fun_prop
  · simp only [push,hi,↓reduceIte]
    fun_prop

lemma gap_indep_rest (d : ℕ) : IndepFun (gap d 0) (rest d) law := by
  let s : Set (ℕ × ℕ) := {(d,0)}
  let t := Set.range (shift d)
  have hd : Disjoint s t := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hx ⟨p,rfl⟩
    exact shift_skip d p hx
  have h := gap_independent.indepFun_set s t hd (fun i => (gap_law i.1 i.2).measurable)
  let φ (f : s → ℝ) := f ⟨(d,0),rfl⟩
  let ψ (f : t → ℝ) : Ω := fun p => f ⟨shift d p,p,rfl⟩
  exact h.comp (φ := φ) (ψ := ψ) (by unfold φ;fun_prop) (by unfold ψ;fun_prop)

lemma push_inverse (d : ℕ) (ω : Ω) : push d (gap d 0 ω) (rest d ω) = ω := by
  funext p
  obtain ⟨i,j⟩ := p
  by_cases hi : i = d
  · subst i
    cases j <;> simp [push,gap,rest,shift]
  · simp [push,rest,shift,hi]

lemma push_preserving (d : ℕ) :
    MeasurePreserving (fun p : ℝ × Ω => push d p.1 p.2) ((expMeasure 1).prod law) law := by
  have hr : law.map (rest d) = law :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ × ℕ => expMeasure 1) (shift_inj d)
  have hx := (gap_law d 0).measurable
  have hy := rest_measurable d
  have he := (gap_indep_rest d).map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  rw [hr,(gap_law d 0).map_eq] at he
  refine ⟨push_measurable d,?_⟩
  rw [←he,Measure.map_map (push_measurable d) (hx.prodMk hy)]
  have hh : ((fun p : ℝ × Ω => push d p.1 p.2) ∘ fun ω => (gap d 0 ω,rest d ω)) = id :=
    funext (push_inverse d)
  rw [hh,Measure.map_id]

end CliqueSubdivisions.Arrival.Exponential
