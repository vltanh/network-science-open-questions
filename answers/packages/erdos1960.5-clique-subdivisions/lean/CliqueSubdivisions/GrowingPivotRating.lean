module

public import CliqueSubdivisions.GrowingPivotRoots

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity Pivot

variable {m n D B b k u : ℕ} {A : Finset (Fin n)} {v : Word A.card m} {L : ℝ}

/-- A completion realizes the prescribed degree counts on the specified core. -/
def possible (D B b : ℕ) (A : Finset (Fin n)) (T : EdgeSet n) :=
  missing D B b T ∧ ∃ S, verts S = A ∧ within A S = T ∧
    hubs D b S ∧ hubs (D-1) (2*B) S ∧ ¬ hubs (D+1) 1 S

def penalty (D B b : ℕ) (A : Finset (Fin n)) (T : EdgeSet n) : ℝ :=
  if possible D B b A T then (pivots (hubs D b) T).card else 0

def rating (D B b : ℕ) (A : Finset (Fin n)) (v : Word A.card m) : ℝ :=
  if Eligible v then penalty D B b A (readEdges A v) else 0

def fee (D B b k : ℕ) (L : ℝ) :=
  16 * (risk (max D B) k * (↑(b * D * (D+1) : ℕ) * L))

lemma fee_nonneg (D B b k : ℕ) (hl : 0 ≤ L) : 0 ≤ fee D B b k L := by
  unfold fee risk
  positivity

lemma capacity_possible (hp : possible D B b A (readEdges A v)) (hv : Eligible v) :
    Capacity D B b v := by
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

/-- Pivotal marks use just the top roots even though the search uses every port. -/
lemma shuffle_bound (hD : 4 ≤ D) (hb : b ≤ B)
    (hk : 65536*(max D B+1)^4 ≤ k) (hu : k^7 ≤ u) (hm : 2*m = 2*A.card+u)
    (hl : 0 ≤ L) (hL : slots m ≤ L*u) (hs : 32 ≤ A.card) (hu' : 160*(D+1)*u ≤ A.card)
    (v : Word A.card m) :
    (∑ π : Shuffle m, rating D B b A (v ∘ π.symm)) ≤
      (∑ π : Shuffle m, bit (Eligible (v ∘ π.symm))) * fee D B b k L := by
  by_cases hf : Capacity D B b v
  · obtain ⟨W,U,hW,hU,hdis,hw,hw'⟩ := hf.reserve
    have hP : (W ∪ U).card = B := by
      rw [card_union_of_disjoint hdis,hW,hU,Nat.add_sub_cancel' hb]
    have hp (x) (hx : x ∈ W ∪ U) : D-1 ≤ freq v x := by
      rcases mem_union.mp hx with hh|hh
      · exact (Nat.sub_le D _).trans (hw _ hh)
      exact hw' _ hh
    have hf' := port_branches hf hD hp
    have hh (x) (hx : x ∈ W) : 3 ≤ freq v x := (show 3 ≤ D by omega).trans (hw _ hx)
    have hbr := branches_bound hf.low hm
    have hL' := hL.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hbr) hl)
    refine (weighted_search (K := b * D * (D+1)) hk (hu.trans hbr) (port_count hP hf.high)
      hf' hL' (fun π => rating D B b A (v ∘ π.symm)) ?_ ?_).trans ?_
    · intro π hroute
      unfold rating
      split
      · rename_i hv
        have ht := routed_all hW hU hdis hw hw' hf' (read_realizes (A := A) hv.1) hroute
        exact ite_eq_right fun he => ht he.1
      rfl
    · intro q hq
      obtain ⟨π,hπ⟩ := hq
      obtain rfl := (group_iff.mp hπ).symm
      refine ⟨_,marked_subset (pairs_kernel v π) hh,?_,?_⟩
      · rw [← hW]
        exact marked_card hf.high _ _
      intro φ hφ
      rw [← group_iff.mp hφ,rating]
      split
      · rename_i hv
        unfold penalty
        split
        · rw [← hW]
          exact Nat.cast_le.mpr (pivotal_count (read_realizes hv.1) hf.low
            (fun _ hx => ⟨hh _ hx,hw _ hx⟩))
        positivity
      positivity
    rw [fee,← mul_assoc _ 16]
    exact mul_le_mul_of_nonneg_right (eligible_count hf.fit hm hs hu')
      (mul_nonneg (risk_nonneg _ _) (by positivity))
  have he (π : Shuffle m) : rating D B b A (v ∘ π.symm) = 0 := by
    unfold rating
    split
    · rename_i hv
      exact ite_eq_right fun h => hf ((capacity_possible h hv).congr (funext fun i =>
        (freq_change π v i).symm))
    rfl
  simp only [he,sum_const_zero]
  exact mul_nonneg (sum_nonneg fun _ _ => bit_nonneg _) (fee_nonneg _ _ _ _ hl)

end

end CliqueSubdivisions.GrowingPivot
