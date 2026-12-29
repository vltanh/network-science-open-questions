module

public import TieVolume.Defs

@[expose] public section
open MeasureTheory Finset
open scoped Classical
noncomputable section

namespace TieVolume

variable {d k l : ℕ}

theorem boxVolume (k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    volume.real (box k r) = r^k := by
  rw [measureReal_def, box, Real.volume_Icc_pi_toReal (a := (0 : Coord k)) (fun _ => hr)]
  simp

theorem boxCompact (k : ℕ) (r : ℝ) : IsCompact (box k r) := isCompact_Icc

private theorem chamberMeasurable (k : ℕ) : MeasurableSet (chamber k) := by
  have h : chamber k = box k 1 ∩ ⋂ (i : Fin k) (j : Fin k) (_ : i < j), {x : Coord k | x i < x j} := by
    ext x
    simp [chamber, StrictMono]
  rw [h]
  refine (boxCompact k 1).measurableSet.inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_)
  exact (isOpen_lt (show Continuous (fun x : Coord k => x i) from continuous_apply i)
    (continuous_apply j)).measurableSet

private theorem permPreserves (p : Equiv.Perm (Fin k)) :
    MeasurePreserving (fun x : Coord k => x ∘ p) := by
  have h := volume_measurePreserving_piCongrLeft (fun _ => ℝ) p.symm
  have he : (fun x : Coord k => x ∘ p) = ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) p.symm) := by
    funext x i
    change x (p i) = Equiv.piCongrLeft (fun _ => ℝ) p.symm x i
    have hs := Equiv.piCongrLeft_apply_apply (fun _ => ℝ) p.symm x (p i)
    simpa using hs.symm
  rw [he]
  exact h

/-- Permuted strict order regions are disjoint in the unit cube. See `lem:chamber`. -/
theorem orderedVolume (k : ℕ) :
    (k.factorial : ℝ) * volume.real (chamber k) ≤ 1 := by
  let C := fun p : Equiv.Perm (Fin k) => (fun x : Coord k => x ∘ p) ⁻¹' chamber k
  have hd : Pairwise (Function.onFun Disjoint C) := by
    intro p q hp
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h₁ := (show x ∘ p ∈ chamber k from hx).2
    have h₂ := (show x ∘ q ∈ chamber k from hy).2
    have hm : StrictMono (p.symm ∘ q) := by
      intro i j h
      exact h₁.lt_iff_lt.mp (by simpa using h₂ h)
    apply hp
    apply Equiv.ext
    intro i
    have hi : p.symm (q i) = i := congrFun hm.eq_id i
    exact (p.symm_apply_eq.mp hi).symm
  have hu (p : Equiv.Perm (Fin k)) : C p ⊆ box k 1 := by
    intro x hx
    have h := (show x ∘ p ∈ chamber k from hx).1
    exact ⟨fun i => by simpa using h.1 (p.symm i), fun i => by simpa using h.2 (p.symm i)⟩
  have hv (p : Equiv.Perm (Fin k)) : volume.real (C p) = volume.real (chamber k) :=
    (permPreserves p).measureReal_preimage (chamberMeasurable k).nullMeasurableSet
  have hn := (boxCompact k 1).measure_lt_top (μ := volume)
  have ht := measureReal_mono (μ := volume) (Set.iUnion_subset hu) hn.ne
  rw [measureReal_iUnion_fintype hd
    (fun p => (chamberMeasurable k).preimage (permPreserves p).measurable)
    (fun p => (lt_of_le_of_lt (measure_mono (hu p)) hn).ne), boxVolume k 1 (by norm_num)] at ht
  simpa only [hv, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, one_pow] using ht

end TieVolume
