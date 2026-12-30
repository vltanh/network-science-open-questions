module

public import FiberBound.Quiet

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound.Growth

open MeasureTheory

variable {G : Type} {A B : Finset G} {r : ℝ} {ω : G → ℝ}

lemma quiet_map (A : Finset G) (r : ℝ) (π : Equiv.Perm G) (ω : G → ℝ) :
    actOnLabels π ω ∈ quiet (A.map π.toEmbedding) r ↔ ω ∈ quiet A r := by
  rw [mem_quiet,mem_quiet]
  constructor
  · exact fun h i hi => by simpa using h (π i) (by simp [hi])
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    simpa using h j hj

lemma quiet_union (ha : A.Nonempty) (h : ω ∈ quiet A r) (hp : picked A ω = picked B ω) :
    ω ∈ quiet (A ∪ B) r := by
  obtain ⟨i,hi⟩ := picked_nonempty ha ω
  have h₁ := mem_quiet.mp h i (mem_picked.mp hi).1
  rw [hp] at hi
  refine mem_quiet.mpr fun j hj => ?_
  rcases mem_union.mp hj with hj|hj
  · exact mem_quiet.mp h j hj
  · exact h₁.trans ((mem_picked.mp hi).2 j hj)

/-- The winning coordinate is unique and arrives before the cutoff. -/
def quick (A : Finset G) (r : ℝ) (i : G) : (G → ℝ) → ℝ := (quiet A r)ᶜ.indicator (wins A i)

lemma quick_int (A : Finset G) (r : ℝ) (i : G) : Integrable (quick A r i) (priorities G) :=
  (wins_int A i).indicator (quiet_measurable _ _).compl

lemma quick_swap {v w : G} (hv : v ∈ A) (hw : w ∈ A) (r : ℝ) :
    (∫ ω, quick A r v ω ∂priorities G) = ∫ ω, quick A r w ω ∂priorities G := by
  let π : Equiv.Perm G := Equiv.swap v w
  have he : A.map π.toEmbedding = A := by
    ext i
    rw [mem_map_equiv]
    by_cases hi : i = v
    · simp [hi,π,hv,hw]
    by_cases hj : i = w
    · simp [hj,π,hv,hw]
    simp [π,Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [← (priority_move π).integral_comp' (quick A r w)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have h : picked A (actOnLabels π ω) = {w} ↔ picked A ω = {v} := by
    have ha := picked_map A ω π
    rw [he] at ha
    have hes : ({v} : Finset G).map π.toEmbedding = {w} := by simp [π]
    rw [ha,← hes]
    exact (Finset.map_injective _).eq_iff
  have hq := quiet_map A r π ω
  rw [he] at hq
  simp only [quick,Set.indicator,Set.mem_compl_iff,hq,wins,h]

lemma quick_mean {v : G} (hv : v ∈ A) (r : ℝ) :
    (∫ ω, quick A r v ω ∂priorities G) =
      (1-(priorities G).real (quiet A r)) / A.card := by
  have h : (fun ω => ∑ i ∈ A, quick A r i ω) =ᵐ[priorities G]
      (quiet A r)ᶜ.indicator (1 : (G → ℝ) → ℝ) := by
    filter_upwards [ae_picked ⟨v,hv⟩] with ω hω
    obtain ⟨i,hi,he⟩ := hω
    by_cases hq : ω ∈ quiet A r <;> simp [quick,Set.indicator,wins,hq,he,hi]
  have hs := integral_congr_ae h
  rw [integral_finsetSum A (fun i _ => quick_int _ _ i),
    integral_indicator_one (quiet_measurable A r).compl,measureReal_compl (quiet_measurable _ _),
    probReal_univ] at hs
  have he : ∑ i ∈ A, (∫ ω, quick A r i ω ∂priorities G) =
      ∑ _ ∈ A, (∫ ω, quick A r v ω ∂priorities G) :=
    sum_congr rfl fun _ hi => quick_swap hi hv r
  rw [he,sum_const,nsmul_eq_mul] at hs
  rw [eq_div_iff (by exact_mod_cast (card_pos.mpr ⟨v,hv⟩).ne'),mul_comm]
  exact hs

lemma quick_bound (ha : A.Nonempty) (B : Finset G) (r : ℝ) (ω : G → ℝ) :
    (∑ i ∈ A ∩ B, quick (A ∪ B) r i ω) ≤
      if ω ∉ quiet A r ∧ picked A ω = picked B ω then 1 else 0 := by
  by_cases h : ω ∈ quiet (A ∪ B) r
  · simp only [quick,Set.indicator_of_notMem (show ω ∉ (quiet (A ∪ B) r)ᶜ from
      fun h' => h' h),sum_const_zero]
    split <;> norm_num
  simp only [quick,Set.indicator_of_mem (show ω ∈ (quiet (A ∪ B) r)ᶜ from h)]
  refine (win_bound A B ω).trans ?_
  by_cases hp : picked A ω = picked B ω
  · simp [hp,show ω ∉ quiet A r from fun hq => h (quiet_union ha hq hp)]
  · simp [hp]

end FiberBound.Growth
