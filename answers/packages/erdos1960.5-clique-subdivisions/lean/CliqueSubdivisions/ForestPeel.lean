module

public import CliqueSubdivisions.ForestClean

/-! Expose the neighbours of a marked vertex and pass its marks to the
neighbours. The bound depends on the sizes of the vertex and mark sets. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Simplicity

variable {n : ℕ} {S : EdgeSet n} {V X B : Finset (Fin n)} {v : Fin n} {w : ℝ}

lemma no_edges (h : Inside V S) (hv : V.card ≤ 1) : S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have hl := (card_le_card (h e he)).trans hv
  rw [ends_card] at hl
  omega

lemma mass_mono (hw : 0 ≤ w) {W T : Finset (EdgeSet n)} (h : W ⊆ T) :
    mass W w ≤ mass T w :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

lemma mass_peel (hw : 0 ≤ w) (hX : X ⊆ V) (hv : v ∈ X) :
    mass (forests V X) w ≤
      ∑ J ∈ (V \ X).powerset, w^J.card * mass (forests (V.erase v) (X.erase v ∪ J)) w := by
  have hd : Disjoint ({v} : Finset (Fin n)) (V.erase v) := by simp
  have he : {v} ∪ V.erase v = V := by simp [hX hv]
  have hin (S : EdgeSet n) (hS : S ∈ forests V X) : Inside ({v} ∪ V.erase v) S :=
    he.symm ▸ (mem_forests.mp hS).1
  have hs (S : EdgeSet n) (_ : S ∈ forests V X) : sparse {v} (V.erase v) S :=
    fun u _ => (card_le_card (filter_subset _ _)).trans (card_singleton v).le
  have hi (S : EdgeSet n) (_ : S ∈ forests V X) : within {v} S ∈ ({∅} : Finset (EdgeSet n)) :=
    mem_singleton.mpr (no_edges (fun _ ht => (mem_filter.mp ht).2) (card_singleton v).le)
  have hm := partition hd hw {∅} (V \ X).powerset
    (fun J => forests (V.erase v) (X.erase v ∪ J)) hin hs
    (fun _ hS => mem_powerset.mpr (marks_free hX (mem_forests.mp hS) hv)) hi
    (fun _ hS => mem_forests.mpr (erase_clean hX (mem_forests.mp hS) hv))
  simpa only [card_singleton,Nat.cast_one,one_mul,
    show mass ({∅} : Finset (EdgeSet n)) w = 1 by simp [mass]] using hm

lemma sum_powerset_bound (V : Finset (Fin n)) {f : Finset (Fin n) → ℝ} {g : ℕ → ℝ}
    (h : ∀ J ⊆ V, f J ≤ g J.card) :
    (∑ J ∈ V.powerset, f J) ≤ ∑ j ∈ range (V.card+1), (V.card.choose j:ℝ)*g j := by
  rw [sum_powerset]
  apply sum_le_sum
  intro j _
  rw [← card_powersetCard,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro J hJ
  obtain ⟨hj,hc⟩ := mem_powersetCard.mp hJ
  exact (h J hj).trans_eq (congrArg g hc)

lemma mass_step (hw : 0 ≤ w) (hX : X ⊆ V) (hv : v ∈ X)
    (ih : ∀ U : Finset (Fin n), U ⊂ V → ∀ J ⊆ U, mass (forests U J) w ≤ freeWeight w U.card J.card) :
    mass (forests V X) w ≤ freeWeight w V.card X.card := by
  refine (mass_peel hw hX hv).trans ?_
  have hl (J : Finset (Fin n)) (hJ : J ⊆ V \ X) :
      w^J.card * mass (forests (V.erase v) (X.erase v ∪ J)) w ≤
        w^J.card * freeWeight w (V.erase v).card ((X.erase v).card + J.card) := by
    have he : J ⊆ V.erase v := by
      intro u hu
      obtain ⟨h,hn⟩ := mem_sdiff.mp (hJ hu)
      exact mem_erase.mpr ⟨fun e => hn (e.symm ▸ hv),h⟩
    have hd : Disjoint (X.erase v) J :=
      disjoint_left.mpr fun _ hx hj => (mem_sdiff.mp (hJ hj)).2 (mem_erase.mp hx).2
    rw [← card_union_of_disjoint hd]
    exact mul_le_mul_of_nonneg_left (ih _ (erase_ssubset (hX hv)) _
      (union_subset (erase_subset_erase _ hX) he)) (by positivity)
  refine (sum_powerset_bound _ (g := fun j =>
    w^j * freeWeight w (V.erase v).card ((X.erase v).card + j)) hl).trans_eq ?_
  have he : (V.erase v).card = (X.erase v).card + (V \ X).card := by
    have := card_erase_add_one (hX hv)
    have := card_erase_add_one hv
    have := card_sdiff_add_card_eq_card hX
    omega
  have hf := free_step (X.erase v).card (V \ X).card w
  rw [← he,card_erase_add_one hv,card_erase_add_one (hX hv)] at hf
  simp only [mul_assoc] at hf
  exact hf.symm

lemma mass_free (hw : 0 ≤ w) (hX : X ⊆ V) :
    mass (forests V X) w ≤ freeWeight w V.card X.card := by
  induction V using Finset.strongInductionOn generalizing X with
  | _ V ih =>
    by_cases hV : V = ∅
    · subst V
      have hl : forests ∅ X ⊆ ({∅} : Finset (EdgeSet n)) := fun S hS =>
        mem_singleton.mpr (no_edges (mem_forests.mp hS).1 (by simp))
      exact (mass_mono hw hl).trans_eq (by simp [mass,freeWeight])
    by_cases h : X.Nonempty
    · obtain ⟨v,hv⟩ := h
      exact mass_step hw hX hv ih
    have hx := not_nonempty_iff_eq_empty.mp h
    subst X
    obtain ⟨v,hv⟩ := ne_empty_iff_nonempty.mp hV
    have hl : forests V ∅ ⊆ forests V {v} := fun _ hS =>
      mem_forests.mpr (mark_one (mem_forests.mp hS) v)
    refine (mass_mono hw hl).trans ?_
    rw [card_empty,free_mark,← card_singleton v]
    exact mass_step hw (singleton_subset_iff.mpr hv) (mem_singleton_self _) ih

end

end CliqueSubdivisions.Forest
