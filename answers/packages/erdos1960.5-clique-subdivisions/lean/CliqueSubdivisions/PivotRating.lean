module

public import CliqueSubdivisions.PivotVolume

/-! Bound the pivotal count times the indicator of subdivision failure
on shuffles with specified degrees. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity

variable {m n R D k u : ℕ} {H : SimpleGraph (Fin R)} {A : Finset (Fin n)} {S T : EdgeSet n}
    {v : Word A.card m} {L : ℝ}

def supply_ok (H : SimpleGraph (Fin R)) (D : ℕ) (S : EdgeSet n) :=
  hubs D (demand H D) S ∧ hubs (D-1) (2*R) S ∧ ¬ hubs (D+1) 1 S

def possible (H : SimpleGraph (Fin R)) (D : ℕ) (A : Finset (Fin n)) (T : EdgeSet n) :=
  (¬ occurs H T) ∧ ∃ S, verts S = A ∧ within A S = T ∧ supply_ok H D S

def penalty (H : SimpleGraph (Fin R)) (D : ℕ) (A : Finset (Fin n)) (T : EdgeSet n) : ℝ :=
  if possible H D A T then (pivots (hubs D (demand H D)) T).card else 0

def rating (H : SimpleGraph (Fin R)) (D : ℕ) (A : Finset (Fin n)) (v : Word A.card m) : ℝ :=
  if Eligible v then penalty H D A (readEdges A v) else 0

def cap (H : SimpleGraph (Fin R)) (D : ℕ) := demand H D * D * (D+1)

def fee (H : SimpleGraph (Fin R)) (D k : ℕ) (L : ℝ) :=
  16 * (risk (max D R) k * (cap H D * L))

lemma fee_nonneg (H : SimpleGraph (Fin R)) (D k : ℕ) (hl : 0 ≤ L) : 0 ≤ fee H D k L := by
  unfold fee risk
  positivity

lemma fit_possible (hp : possible H D A (readEdges A v)) (hv : Eligible v) : Fit H D v := by
  obtain ⟨_,S,hA,hT,hb,hl,hn⟩ := hp
  have hA' : A = core (host S) := hA.symm
  have hr : Realizes A (within A S) v := hT.symm ▸ read_realizes hv.1
  have he (j : Fin A.card) :
      freq v j = (nbr (host S) (core (host S)) (name A j)).card := by
    rw [realized_degree hr,internal_neighbors _ _ (name_mem A j)]
    exact congrArg card (congrArg (fun B => nbr (host S) B (name A j)) hA')
  have hm (j : Fin A.card) : name A j ∈ core (host S) := hA' ▸ name_mem A j
  have hh (j : Fin A.card) : freq v j ≤ D := by
    by_contra! h'
    have hf : 0 < supply (host S) (freq v j) :=
      card_pos.mpr ⟨name A j, mem_filter.mpr ⟨hm j,(he j).le⟩⟩
    exact (max_supply hn _ h').not_gt hf
  have hs (d : ℕ) : (heavy v d).card = supply (host S) d := by
    apply card_bij (fun j _ => name A j)
    · intro j hj
      exact mem_filter.mpr ⟨hm j, by rw [← he];exact (mem_filter.mp hj).2⟩
    · intro _ _ _ _ he'; exact name_inj A he'
    intro i hi
    have hi' : i ∈ A := by rw [hA']; exact (mem_filter.mp hi).1
    obtain ⟨j,rfl⟩ := name_surj hi'
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [he]; exact (mem_filter.mp hi).2⟩,rfl⟩
  exact ⟨hv.2,hh,le_trans hb (hs D).ge,le_trans hl (hs (D-1)).ge⟩

lemma shuffle_bound (hH : ∀ i, 2 ≤ deg H i) (hd : ∀ i, deg H i ≤ D) (hD : 4 ≤ D)
    (hk : 65536*(max D R+1)^4 ≤ k) (hu : k^7 ≤ u) (hm : 2*m = 2*A.card+u)
    (hl : 0 ≤ L) (hL : slots m ≤ L*u) (hs : 32 ≤ A.card) (hu' : 160*(D+1)*u ≤ A.card)
    (v : Word A.card m) :
    (∑ π : Shuffle m, rating H D A (v ∘ π.symm)) ≤
      (∑ π : Shuffle m, bit (Eligible (v ∘ π.symm))) * fee H D k L := by
  by_cases hf : Fit H D v
  · obtain ⟨ρ,r,hr,hf'⟩ := root_arms hD hd hf
    obtain ⟨W,hc,hW⟩ := high_set hf
    have hW' (x) (hx : x ∈ W) : 3 ≤ freq v x := (show 3 ≤ D by omega).trans (hW _ hx)
    have hb := branches_bound hf.low hm
    have hL' := hL.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) hl)
    refine (weighted_search (K := cap H D) hk (hu.trans hb) (arc_count H D)
      hf' hL' (fun π => rating H D A (v ∘ π.symm)) ?_ ?_).trans ?_
    · intro π hroute
      unfold rating
      split
      · rename_i hv
        have ht : occurs H (readEdges A (v ∘ π.symm)) :=
          routed_occurs hH hr hf' (read_realizes hv.1) hroute
        exact ite_eq_right fun he => he.1 ht
      rfl
    · intro q hq
      obtain ⟨π,hπ⟩ := hq
      obtain rfl := (group_iff.mp hπ).symm
      refine ⟨_,marked_subset (pairs_kernel v π) hW',?_,?_⟩
      · rw [cap,← hc]
        exact marked_card hf.high _ _
      intro φ hφ
      rw [← group_iff.mp hφ,rating]
      split
      · rename_i hv
        unfold penalty
        split
        · rw [← hc]
          exact Nat.cast_le.mpr (pivotal_count (read_realizes hv.1) hf.low
            (fun _ hx => ⟨hW' _ hx,hW _ hx⟩))
        positivity
      positivity
    rw [fee,← mul_assoc _ 16]
    exact mul_le_mul_of_nonneg_right (eligible_count hf hm hs hu')
      (mul_nonneg (risk_nonneg _ _) (by positivity))
  have he (π : Shuffle m) : rating H D A (v ∘ π.symm) = 0 := by
    unfold rating
    split
    · rename_i hv
      exact ite_eq_right fun h => hf (fit_eq (fit_possible h hv) (funext fun i =>
        (freq_change π v i).symm))
    rfl
  simp only [he,sum_const_zero]
  exact mul_nonneg (sum_nonneg fun _ _ => bit_nonneg _) (fee_nonneg _ _ _ hl)

end

end CliqueSubdivisions.Pivot
