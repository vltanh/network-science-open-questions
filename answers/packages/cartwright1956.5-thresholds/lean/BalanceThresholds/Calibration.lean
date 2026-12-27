module

public import BalanceThresholds.Signed
import Mathlib.Tactic.Linarith

@[expose] public section
open Finset

namespace BalanceThresholds

variable {E X : Type} [DecidableEq E] [Fintype E]

omit [DecidableEq E] in
theorem in_support {w : E → ℝ} {e : E} : e ∈ support w ↔ 0 < w e := by
  simp [support]

/-- Every nonnegative calibration admits a chain of nonempty superlevel
    sets with strictly positive widths. See `lem:calibration`. -/
theorem calibration (w : E → ℝ) (pos : ∀ e, 0 ≤ w e) :
    ∃ (C : Finset (Finset E)) (width : Finset E → ℝ), Nested C ∧
      (∀ S ∈ C, S.Nonempty ∧ S ⊆ support w ∧ 0 < width S) ∧
      (∀ e, strength C width e = w e) ∧
      ((support w).Nonempty → support w ∈ C) := by
  classical
  generalize hs : support w = S
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨d, hd, minD⟩ := S.exists_min_image w hn
      have wd := in_support.mp (hs.symm ▸ hd : d ∈ support w)
      let v := fun e => if e ∈ S then w e - w d else 0
      have vn : ∀ e, 0 ≤ v e := by
        intro e
        unfold v
        split
        · exact sub_nonneg.mpr (minD _ ‹_›)
        · exact le_refl _
      have smaller : support v ⊂ S := by
        refine ⟨?_, fun h => ?_⟩
        · intro a ha
          by_contra an
          exact (lt_irrefl (0 : ℝ)) (by simpa [v, an] using in_support.mp ha)
        · have lt := in_support.mp (h hd)
          simp [v, hd] at lt
      obtain ⟨C, b, chain, good, rep, _⟩ := ih _ smaller v vn rfl
      have incl : ∀ T ∈ C, T ⊆ S :=
        fun T ht => (good T ht).2.1.trans smaller.1
      have fresh : S ∉ C := fun h => smaller.2 (good _ h).2.1
      refine ⟨insert S C, fun T => if T = S then w d else b T, ?_, ?_, ?_, ?_⟩
      · intro A ha B hb
        rcases mem_insert.mp ha with rfl | hA
        · rcases mem_insert.mp hb with rfl | hB
          · exact Or.inl Subset.rfl
          · exact Or.inr (incl _ hB)
        · rcases mem_insert.mp hb with rfl | hB
          · exact Or.inl (incl _ hA)
          · exact chain _ hA _ hB
      · intro T ht
        rcases mem_insert.mp ht with rfl | h
        · exact ⟨hn, Subset.rfl, by simpa using wd⟩
        · have ne : T ≠ S := fun eq => fresh (eq ▸ h)
          exact ⟨(good _ h).1, incl _ h, by simpa [ne] using (good _ h).2.2⟩
      · intro e
        unfold strength
        rw [sum_insert fresh]
        have tail : (∑ T ∈ C, if e ∈ T then (if T = S then w d else b T) else 0) = v e := by
          rw [← rep e]
          exact sum_congr rfl fun T ht => by
            have ne : T ≠ S := fun eq => fresh (eq ▸ ht)
            simp [ne]
        rw [tail]
        by_cases mem : e ∈ S
        · simp [v, mem]
        · have z : w e = 0 := le_antisymm (le_of_not_gt fun h =>
            mem (hs ▸ (in_support.mpr h : e ∈ support w))) (pos e)
          simp [mem, v, z]
      · exact fun _ => mem_insert_self _ _
    · refine ⟨∅, fun _ => 0, by simp [Nested], by simp, fun e => ?_, fun h => (hn h).elim⟩
      have z : w e = 0 := le_antisymm (le_of_not_gt fun h =>
        hn ⟨e, hs ▸ (in_support.mpr h : e ∈ support w)⟩) (pos e)
      simp [strength, z]

end BalanceThresholds
