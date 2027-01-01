module

public import CliqueSubdivisions.ForestPeel

/-! At a fixed core vertex set and internal edge count, the exterior is
bounded by the forest weights. A graph has weight w raised to its edge count. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Simplicity

variable {n m : ℕ} {C B : Finset (Fin n)} {S : EdgeSet n} {w : ℝ}

lemma outer_leaf (he : verts S = C) (hB : B ⊆ Cᶜ) (hh : B.Nonempty) :
    ∃ v ∈ B, (nbr (host S) (C ∪ B) v).card ≤ 1 := by
  by_contra! hn
  have ht : Thick (host S) (C ∪ B) := by
    intro u hu
    rcases mem_union.mp hu with hu|hu
    · have h : Thick (host S) C := he ▸ core_thick _
      exact (h u hu).trans (card_le_card (nbr_mono le_rfl subset_union_left _))
    exact hn u hu
  obtain ⟨v,hv⟩ := hh
  have h : v ∈ verts S := subset_core ht (mem_union_right _ hv)
  exact mem_compl.mp (hB hv) (he ▸ h)

lemma outer_sparse (he : verts S = C) : sparse C Cᶜ S := by
  intro v hv
  obtain ⟨u,hu,hd⟩ := outer_leaf he (singleton_subset_iff.mpr hv) (singleton_nonempty v)
  rw [mem_singleton.mp hu] at hd
  exact (card_le_card (nbr_mono le_rfl subset_union_left _)).trans hd

lemma outer_clean (he : verts S = C) :
    clean Cᶜ (marks C Cᶜ S) (within Cᶜ S) := by
  refine ⟨fun _ he' => (mem_filter.mp he').2,fun B hB hh => ?_⟩
  obtain ⟨v,hv,hd⟩ := outer_leaf he hB hh
  have hl : (if v ∈ marks C Cᶜ S then 1 else 0) ≤ (nbr (host S) C v).card := by
    split
    · rename_i hv'
      obtain ⟨u,hu,ha⟩ := (mark_iff.mp hv').2
      exact card_pos.mpr ⟨u,(nbr_mem _ _ _ _).mpr ⟨hu,ha⟩⟩
    exact Nat.zero_le _
  have hdis : Disjoint C B := disjoint_left.mpr fun _ hc hb => mem_compl.mp (hB hb) hc
  have hu : (nbr (host S) (C ∪ B) v).card =
      (nbr (host S) C v).card + (nbr (host S) B v).card := by
    unfold nbr
    rw [filter_union,card_union_of_disjoint (disjoint_filter_filter hdis)]
  refine ⟨v,hv,?_⟩
  rw [load,nbr_internal (hB hv) hB]
  omega

/-- Graphs with core vertex set C and m edges inside the core. -/
def cell (C : Finset (Fin n)) (m : ℕ) :=
  univ.filter fun S => verts S = C ∧ size S = m

lemma cell_iff : S ∈ cell C m ↔ verts S = C ∧ size S = m := by simp [cell]

lemma cell_mass (hw : 0 ≤ w) (C : Finset (Fin n)) (m : ℕ) :
    mass (cell C m) w ≤ (legal C m).card * w^m * rootedWeight C.card (n-C.card) w := by
  have hv (S : EdgeSet n) (hS : S ∈ cell C m) : verts S = C := (cell_iff.mp hS).1
  have hi (S : EdgeSet n) (hS : S ∈ cell C m) : within C S ∈ legal C m := by
    rw [← hv S hS,← (cell_iff.mp hS).2]
    exact within_legal S
  have h := partition (disjoint_compl_right (a := C)) hw (legal C m) (Cᶜ.powerset)
    (forests Cᶜ) (fun S _ _ _ => by simp) (fun S hS => outer_sparse (hv S hS))
    (fun _ _ => mem_powerset.mpr (filter_subset _ _)) hi
    (fun S hS => mem_forests.mpr (outer_clean (hv S hS)))
  have he : mass (legal C m) w = (legal C m).card * w^m := by
    rw [mass,sum_eq_card_nsmul (b := w^m),nsmul_eq_mul]
    intro T hT
    rw [(mem_filter.mp hT).2.1]
  rw [he] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hC : Cᶜ.card = n-C.card := by rw [card_compl,Fintype.card_fin]
  have hh := sum_powerset_bound Cᶜ
    (f := fun J => (C.card*w)^J.card * mass (forests Cᶜ J) w)
    (g := fun j => (C.card*w)^j * freeWeight w Cᶜ.card j)
    (fun J hJ => mul_le_mul_of_nonneg_left (mass_free hw hJ) (by positivity))
  refine hh.trans_eq ?_
  simp only [rootedWeight,hC,mul_assoc]

end

end CliqueSubdivisions.Forest
