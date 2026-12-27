module

public import BalanceThresholds.Defs

@[expose] public section
open Finset

namespace BalanceThresholds

variable {E X : Type} [DecidableEq E]

variable {keep : X → Finset E} {k : ℕ} {A B S J : Finset E}

omit [DecidableEq E] in
theorem Fits.mono (h : Fits keep B) (sub : A ⊆ B) : Fits keep A := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, sub.trans hx⟩

theorem MaxOn.restrict (h : MaxOn keep S J) (hJ : J ⊆ A) (hA : A ⊆ S) :
    MaxOn keep A J := by
  refine ⟨hJ, h.2.1, fun x hx => ?_⟩
  exact (subset_inter (inter_subset_left.trans hA) inter_subset_right).trans (h.2.2 x hx)

theorem MaxOn.forces (h : MaxOn keep S J) (hB : B ⊆ S) (hf : Fits keep B)
    (hJ : J ⊆ B) : B ⊆ J := by
  obtain ⟨x, hx⟩ := hf
  exact (subset_inter hB hx).trans (h.2.2 _ (hJ.trans hx))

theorem MaxOn.realize (h : MaxOn keep S J) : ∃ x, S ∩ keep x = J := by
  obtain ⟨x, hx⟩ := h.2.1
  exact ⟨x, Subset.antisymm (h.2.2 _ hx) (subset_inter h.1 hx)⟩

variable [Fintype E]

omit [DecidableEq E] in
theorem in_profiles (keep : X → Finset E) (x : X) : keep x ∈ profiles keep := by
  classical
  exact mem_filter.mpr ⟨mem_univ _, x, rfl⟩

omit [DecidableEq E] in
theorem of_profile (h : A ∈ profiles keep) : ∃ x, keep x = A := by
  classical
  exact (mem_filter.mp h).2

theorem extend (hJ : J ⊆ S) (hf : Fits keep J) :
    ∃ x, J ⊆ keep x ∧ MaxOn keep S (S ∩ keep x) := by
  classical
  obtain ⟨y, hy⟩ := hf
  let C := (profiles keep).filter (fun K => J ⊆ K)
  obtain ⟨A, ha, opt⟩ := C.exists_max_image (fun K => #(S ∩ K))
    ⟨keep y, mem_filter.mpr ⟨in_profiles _ _, hy⟩⟩
  obtain ⟨x, rfl⟩ := of_profile (mem_filter.mp ha).1
  have good := (mem_filter.mp ha).2
  refine ⟨x, good, inter_subset_left, ⟨x, inter_subset_right⟩, fun z hz => ?_⟩
  have hz' : keep z ∈ C := mem_filter.mpr ⟨in_profiles _ _, (subset_inter hJ good).trans hz⟩
  exact (eq_of_subset_of_card_le (subset_inter inter_subset_left hz) (opt _ hz')).ge

theorem maximal_extension (hJ : J ⊆ S) (hf : Fits keep J) :
    ∃ K, J ⊆ K ∧ MaxOn keep S K := by
  obtain ⟨x, hx, mx⟩ := extend hJ hf
  exact ⟨_, subset_inter hJ hx, mx⟩

/-- The unit repair criterion is equivalent to the extension condition. See
    `thm:unit`. -/
theorem single_iff_extendible (hk : 1 ≤ k) :
    Single keep k ↔ Extendible keep k := by
  constructor
  · intro h A B e sub hb _ ha
    have sub' : insert e A ⊆ insert e B := by grind
    obtain ⟨J, hj, hm⟩ := maximal_extension sub' ha
    have small := h _ _ e hm (hb.mono (by grind))
    exact ⟨insert e B \ J, by grind, small, hm.2.1.mono (by grind)⟩
  · intro h S J e hj hf
    have sub := hj.1
    by_cases he : e ∈ J
    · obtain ⟨D, incl, size, fit⟩ := h (J.erase e) (S.erase e) e
        (by grind) hf (notMem_erase _ _) (by rw [insert_erase he]; exact hj.2.1)
      have hstop := hj.forces (by grind) fit (by grind)
      exact (card_le_card (show S \ J ⊆ D by grind)).trans size
    · have hstop := hj.forces (erase_subset _ _) hf (by grind)
      exact le_trans (card_le_one.mpr (by grind)) hk

end BalanceThresholds
