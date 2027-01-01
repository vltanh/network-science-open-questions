module

public import CliqueSubdivisions.ForestBoundary

/-! A vertex with an edge to the core carries a mark. An induced set of
exterior vertices can be peeled when some vertex has degree plus mark at most one. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Simplicity

variable {n : ℕ} {S : EdgeSet n} {V X B : Finset (Fin n)} {v : Fin n}

def load (S : EdgeSet n) (X B : Finset (Fin n)) (v : Fin n) :=
  (nbr (host S) B v).card + if v ∈ X then 1 else 0

/-- Every nonempty induced set has a removable vertex after accounting for marks. -/
def clean (V X : Finset (Fin n)) (S : EdgeSet n) :=
  Inside V S ∧ ∀ B ⊆ V, B.Nonempty → ∃ v ∈ B, load S X B v ≤ 1

def forests (V X : Finset (Fin n)) := univ.filter (clean V X)

lemma mem_forests : S ∈ forests V X ↔ clean V X S := by simp [forests]

lemma insert_degree (hv : v ∉ B) (u : Fin n) (S : EdgeSet n) :
    (nbr (host S) (insert v B) u).card =
      (nbr (host S) B u).card + if (host S).Adj v u then 1 else 0 := by
  have hn : v ∉ nbr (host S) B u := fun h => hv (mem_filter.mp h).1
  by_cases h : (host S).Adj v u
  · rw [ite_eq_left h,← card_insert_of_notMem hn]
    unfold nbr
    rw [filter_insert,ite_eq_left h.symm]
  have h' : ¬ (host S).Adj u v := fun g => h g.symm
  rw [ite_eq_right h,add_zero]
  unfold nbr
  rw [filter_insert,ite_eq_right h']

lemma degree_sum_erase (hv : v ∈ B) (S : EdgeSet n) :
    (∑ u ∈ B, (nbr (host S) B u).card) =
      (∑ u ∈ B.erase v, (nbr (host S) (B.erase v) u).card) + 2*(nbr (host S) B v).card := by
  have h (u : Fin n) : (nbr (host S) B u).card =
      (nbr (host S) (B.erase v) u).card + if (host S).Adj v u then 1 else 0 := by
    simpa only [insert_erase hv] using insert_degree (notMem_erase v B) u S
  have he : (B.erase v).filter ((host S).Adj v) = nbr (host S) B v := by
    ext u
    simp only [nbr,mem_filter,mem_erase]
    exact ⟨fun hu => ⟨hu.1.2,hu.2⟩,fun hu => ⟨⟨hu.2.ne.symm,hu.1⟩,hu.2⟩⟩
  rw [← sum_erase_add _ _ hv,
    sum_congr rfl (g := fun u => (nbr (host S) (B.erase v) u).card +
      if (host S).Adj v u then 1 else 0) (fun u _ => h u),sum_add_distrib,sum_boole,he]
  simp only [Nat.cast_id]
  omega

lemma forest_degree (h : clean V ∅ S) (hB : B ⊆ V) (hh : B.Nonempty) :
    (∑ u ∈ B, (nbr (host S) B u).card) + 2 ≤ 2*B.card := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    obtain ⟨v,hv,hle⟩ := h.2 B hB hh
    have hc := card_erase_add_one hv
    simp only [load,notMem_empty,ite_false,add_zero] at hle
    by_cases ht : (B.erase v).Nonempty
    · have he := ih _ (erase_ssubset hv) ((erase_subset _ _).trans hB) ht
      rw [degree_sum_erase hv]
      omega
    have hb : B = {v} := by
      rw [← insert_erase hv,not_nonempty_iff_eq_empty.mp ht]
      rfl
    rw [hb]
    simp [nbr]

lemma mark_one (h : clean V ∅ S) (v : Fin n) : clean V {v} S := by
  refine ⟨h.1,fun B hB hh => ?_⟩
  by_contra! hn
  have hl : ∑ _u ∈ B, 2 ≤ ∑ u ∈ B, load S {v} B u :=
    sum_le_sum fun u hu => hn u hu
  simp only [load,sum_const,smul_eq_mul,sum_add_distrib,sum_boole,Nat.cast_id] at hl
  have hc : (B.filter fun u => u ∈ ({v} : Finset (Fin n))).card ≤ 1 :=
    card_le_one.mpr fun _ hu _ hv => (mem_singleton.mp (mem_filter.mp hu).2).trans
      (mem_singleton.mp (mem_filter.mp hv).2).symm
  have hd := forest_degree h hB hh
  omega

lemma neighbor_marks {u : Fin n} :
    u ∈ marks {v} (V.erase v) S ↔ u ∈ V.erase v ∧ (host S).Adj v u := by
  rw [mark_iff]
  simp [SimpleGraph.adj_comm (G := host S) u v]

lemma marks_free (hX : X ⊆ V) (h : clean V X S) (hv : v ∈ X) :
    marks {v} (V.erase v) S ⊆ V \ X := by
  intro u hu
  obtain ⟨hu,ha⟩ := neighbor_marks.mp hu
  refine mem_sdiff.mpr ⟨(mem_erase.mp hu).2,?_⟩
  intro hx
  have hb : ({v,u} : Finset (Fin n)) ⊆ V := by
    simp [insert_subset_iff,hX hv,hX hx]
  obtain ⟨z,hz,hz'⟩ := h.2 _ hb (by simp)
  have hn : z ∈ X := (show ({v,u} : Finset (Fin n)) ⊆ X by
    simp [insert_subset_iff,hv,hx]) hz
  have hp : 0 < (nbr (host S) {v,u} z).card := by
    apply card_pos.mpr
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨u,(nbr_mem _ _ _ _).mpr ⟨by simp,ha⟩⟩
    rw [mem_singleton.mp hz]
    exact ⟨v,(nbr_mem _ _ _ _).mpr ⟨by simp,ha.symm⟩⟩
  rw [load,ite_eq_left hn] at hz'
  omega

lemma nbr_internal {u : Fin n} (hu : u ∈ V) (hB : B ⊆ V) :
    nbr (host (within V S)) B u = nbr (host S) B u := by
  ext t
  by_cases ht : t ∈ B
  · have he := congrArg (fun A : Finset (Fin n) => t ∈ A) (internal_neighbors V S hu)
    simpa only [nbr,mem_filter,hB ht,ht,true_and] using Iff.of_eq he
  simp [nbr,ht]

lemma erase_clean (hX : X ⊆ V) (h : clean V X S) (hv : v ∈ X) :
    clean (V.erase v) (X.erase v ∪ marks {v} (V.erase v) S) (within (V.erase v) S) := by
  refine ⟨fun _ he => (mem_filter.mp he).2,fun B hB hh => ?_⟩
  have hne : v ∉ B := fun he => notMem_erase _ _ (hB he)
  have hB' := hB.trans (erase_subset _ _)
  by_cases ha : ∃ u ∈ B, (host S).Adj v u
  · obtain ⟨u,hu,ha⟩ := ha
    obtain ⟨z,hz,hz'⟩ := h.2 (insert v B) (insert_subset (hX hv) hB') (by simp)
    have hzv : z ≠ v := by
      rintro rfl
      have hp : 0 < (nbr (host S) (insert z B) z).card :=
        card_pos.mpr ⟨u,(nbr_mem _ _ _ _).mpr ⟨mem_insert_of_mem hu,ha⟩⟩
      rw [load,ite_eq_left hv] at hz'
      omega
    have hzB := (mem_insert.mp hz).resolve_left hzv
    refine ⟨z,hzB,?_⟩
    rw [load,insert_degree hne] at hz'
    rw [load,nbr_internal (hB hzB) hB]
    simp only [mem_union,mem_erase,neighbor_marks,hzv,ne_eq,not_false_eq_true,true_and] at *
    split_ifs at * <;> grind
  obtain ⟨z,hz,hz'⟩ := h.2 B hB' hh
  refine ⟨z,hz,?_⟩
  have hzv : z ≠ v := (mem_erase.mp (hB hz)).1
  have hn : ¬ (host S).Adj v z := fun h => ha ⟨z,hz,h⟩
  rw [load,nbr_internal (hB hz) hB]
  simpa only [load,mem_union,mem_erase,neighbor_marks,hzv,hn,ne_eq,not_false_eq_true,
    true_and,and_false,or_false] using hz'

end

end CliqueSubdivisions.Forest
