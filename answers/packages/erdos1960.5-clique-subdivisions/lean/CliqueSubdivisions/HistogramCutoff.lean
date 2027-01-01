module

public import CliqueSubdivisions.HistogramInfinite
public import CliqueSubdivisions.HistogramLaw

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

namespace Histogram

variable {s u R : ℕ}

private lemma counts_pad (x : Fin s → Fin (R+2)) :
    (fun i : ℕ => (univ.filter fun j => (x j).val = i+2).card) = pad (highCounts x) := by
  funext i
  by_cases hi : i < R
  · rw [pad, dite_eq_left hi, highCounts]
    apply congrArg Finset.card
    ext j
    simp only [mem_filter, Fin.ext_iff, Fin.val_succ]
  rw [pad, dite_eq_right hi, card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  have he := (mem_filter.mp hj).2
  omega

lemma complete_extend (s R u : ℕ) : completeMass s R u = extendMass (conditionedMass s R u) := by
  funext y
  unfold completeMass extendMass
  by_cases hb : BoundedBy R y
  · rw [ite_eq_left hb, conditionedMass]
    apply congrArg (· / weight s R u)
    apply sum_congr rfl
    intro x _
    have h : pad (highCounts x) = y ↔ highCounts x = truncate R y := by
      constructor
      · intro he; rw [← he, truncate_pad]
      · intro he; rw [he, bounded_pad hb]
    simp only [counts_pad, h]
  rw [ite_eq_right hb, sum_eq_zero, zero_div]
  intro x _
  simp only [counts_pad]
  refine ite_eq_right ?_
  rintro ⟨_,rfl⟩
  exact hb (pad_bounded _)

lemma complete_sum (R : ℕ) (hu : u ≤ s) : HasSum (completeMass s R u) 1 := by
  rw [complete_extend]
  exact extend_sum_mass (conditioned_sum R hu)

lemma complete_nonneg (R : ℕ) (hu : u ≤ s) (y : ℕ → ℕ) : 0 ≤ completeMass s R u y := by
  rw [complete_extend, extendMass]
  split
  · exact conditioned_nonneg R hu _
  exact le_rfl

/-- Truncation above the prescribed total retains every labelled outcome. -/
private lemma cutoff_sum (hR : u ≤ R) (F : (Fin s → ℕ) → ℝ) :
    (∑ x : Fin s → Fin (R+2), if (∑ j, (x j).val) = u then F (fun j => (x j).val) else 0) =
    ∑ x : Fin s → Fin (u+2), if (∑ j, (x j).val) = u then F (fun j => (x j).val) else 0 := by
  let down (x : Fin s → Fin (R+2)) (i : Fin s) : Fin (u+2) :=
    ⟨min (x i).val u, by omega⟩
  let up (x : Fin s → Fin (u+2)) (i : Fin s) : Fin (R+2) := ⟨(x i).val, by omega⟩
  have hk {m : ℕ} (x : Fin s → Fin m) (hx : x ∈ univ.filter fun x => (∑ j, (x j).val) = u)
      (i : Fin s) : (x i).val ≤ u := by
    rw [← (mem_filter.mp hx).2]
    exact single_le_sum (f := fun i => (x i).val) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hdown (x : Fin s → Fin (R+2))
      (hx : x ∈ univ.filter fun x => (∑ j, (x j).val) = u) (i : Fin s) :
      (down x i).val = (x i).val := min_eq_left (hk x hx i)
  rw [← sum_filter, ← sum_filter]
  apply sum_nbij' down up
  · intro x hx
    apply mem_filter.mpr
    exact ⟨mem_univ _, (sum_congr rfl (fun i _ => hdown x hx i)).trans (mem_filter.mp hx).2⟩
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro x hx
    exact funext fun i => Fin.ext (hdown x hx i)
  · intro x hx
    exact funext fun i => Fin.ext (min_eq_left (hk x hx i))
  · intro x hx
    exact congrArg F (funext fun i => (hdown x hx i).symm)

lemma complete_cutoff (s : ℕ) (hR : u ≤ R) : completeMass s R u = completeMass s u u := by
  have hw : weight s R u = weight s u u :=
    cutoff_sum hR (fun x : Fin s → ℕ => ∏ j, coeff (x j))
  funext y
  unfold completeMass
  rw [hw]
  apply congrArg (· / weight s u u)
  have h := cutoff_sum hR (fun x : Fin s → ℕ =>
    if (fun i : ℕ => (univ.filter fun j => x j = i+2).card) = y then ∏ j, coeff (x j) else 0)
  simpa only [ite_and] using h

lemma variation_sequence {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (R : ℕ) :
    variation (extendMass (poissonVector (fun i : Fin R => a i.val))) (poissonSequence a) ≤
      (∑' i, a i) - ∑ i ∈ range R, a i := by
  let p := poissonVector (fun i : Fin R => a i.val)
  have hp : HasSum (extendMass p) 1 := extend_sum_mass (vector_sum _)
  have hp₀ (y : ℕ → ℕ) : 0 ≤ extendMass p y := by
    rw [extendMass]
    split
    · exact vector_nonneg (fun i : Fin R => ha i.val) _
    exact le_rfl
  have h := (full_poisson a ha hs).1
  have hc := hp.mul_left (cutoffFactor a R)
  rw [mul_one] at hc
  have he : 1 - cutoffFactor a R ≤ (∑' i, a i) - ∑ i ∈ range R, a i := by
    unfold cutoffFactor
    linarith only [Real.add_one_le_exp ((∑ i ∈ range R, a i) - ∑' i, a i)]
  refine le_trans (variation_loss h hp hp₀ (cutoffFactor a R) (h.sub hc) ?_) he
  intro y
  refine ⟨?_, le_rfl⟩
  rw [extendMass]
  split
  · rename_i hy
    exact le_of_eq ((sequence_pad a (truncate R y)).symm.trans
      (congrArg (poissonSequence a) (bounded_pad hy)))
  rw [mul_zero]
  exact sequence_nonneg ha _

lemma complete_variation {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (R : ℕ)
    (hu : u ≤ s) :
    variation (completeMass s R u) (poissonSequence a) ≤
      variation (conditionedMass s R u) (poissonVector (fun i : Fin R => a i.val)) +
      ((∑' i, a i) - ∑ i ∈ range R, a i) := by
  have h := conditioned_sum R hu
  have hq := vector_sum (fun i : Fin R => a i.val)
  rw [complete_extend, ← variation_extend h.summable hq.summable]
  exact (variation_triangle (extend_sum_mass h).summable (extend_sum_mass hq).summable
    (sequence_sum ha hs).summable).trans (add_le_add_right (variation_sequence ha hs R) _)

end Histogram

theorem histogram_cutoff (s R u : ℕ) (hu : u ≤ s) (hR : u ≤ R) :
    HasSum (completeMass s R u) 1 ∧ completeMass s R u = completeMass s u u := by
  exact ⟨Histogram.complete_sum R hu, Histogram.complete_cutoff s hR⟩

end

end CliqueSubdivisions
