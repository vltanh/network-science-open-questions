module

public import CliqueSubdivisions.PivotRetain

/-! Retained chains lift to physical slots. Activity is invariant under
the matching and under passage through a degree-two vertex. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity

variable {m s : ℕ} {v : Word s m} {W : Finset (Fin s)} {π : Shuffle m}
    {i j : Slot m} {G : Finset (Slot m)}

/-- The physical edge lies on a chain joining retained, paired branch stubs. -/
def active (v : Word s m) (π : Shuffle m) (G : Finset (Slot m)) (i : Slot m) :=
  compressed v π i ∈ G ∧ compressed v π (mate π i) ∈ G ∧
    kernel v π (compressed v π i) = compressed v π (mate π i)

lemma active_mate (h : active v π G i) : active v π G (mate π i) := by
  rw [active,mate_mate]
  exact ⟨h.2.1,h.1,by rw [← h.2.2,kernel_back v π _]⟩

lemma active_branch (hg : Stable v (kernel v π) W G) (hi : i ∈ G) : active v π G i := by
  have hb := hg.sub hi
  have he : compressed v π (mate π i) = i := terminal_eq
    ⟨(branch_iff v _).mp hb,0,by simpa only [mate_mate] using
      (Chain.edge (P := mate π) (τ := Arms.through v) (mate π i))⟩
  rw [active,he,← kernel_eq π hb,kernel_back v π _]
  exact ⟨hg.closed _ hi,hi,rfl⟩

private lemma tail_reach (h : Reaches (mate π) (Arms.through v) (mate π i) j)
    (hi : Arms.through v i ≠ i) :
    Reaches (mate π) (Arms.through v) (Arms.through v i) j := by
  obtain ⟨hj,n,hn⟩ := h
  cases hn with
  | edge => rw [mate_mate] at hj; contradiction
  | @cons n _ _ _ hs =>
    rw [mate_mate] at hs
    exact ⟨hj,n,hs⟩

private lemma add_reach (h : Reaches (mate π) (Arms.through v) i j)
    (hi : Arms.through v i ≠ i) :
    Reaches (mate π) (Arms.through v) (mate π (Arms.through v i)) j := by
  obtain ⟨hj,n,hn⟩ := h
  refine ⟨hj,n+1,.cons ?_ ?_⟩
  · rw [mate_mate,(through_seam v).back]
    exact hi.symm
  rw [mate_mate,(through_seam v).back]
  exact hn

lemma active_seam (hg : Stable v (kernel v π) W G) (ha : active v π G i)
    (hi : Arms.through v i ≠ i) : active v π G (Arms.through v i) := by
  have hx := terminal_eq (tail_reach (terminal_mem (hg.sub ha.2.1)) hi)
  have hy := terminal_eq (add_reach (terminal_mem (hg.sub ha.1)) hi)
  change compressed v π _ = _ at hx hy
  rw [active,hx,hy]
  exact ⟨ha.2.1,ha.1,by rw [← ha.2.2,kernel_back v π _]⟩

def retained (v : Word s m) (π : Shuffle m) (G : Finset (Slot m)) (x : Fin s) :=
  (fibre v x).filter (active v π G)

lemma active_many (hg : Stable v (kernel v π) W G) (ha : active v π G i) :
    2 ≤ (retained v π G (v i)).card := by
  by_cases hi : i ∈ branches v
  · have hh : i ∈ G := by
      have h' := hg.closed _ ha.1
      rw [← kernel_eq π hi,kernel_back v π _] at h'
      exact h'
    refine (hg.many _ hh).trans (card_le_card ?_)
    intro j hj
    obtain ⟨he,hj⟩ := mem_inter.mp hj
    exact mem_filter.mpr ⟨he,active_branch hg hj⟩
  have hn := mt (branch_iff v _).mpr hi
  rw [← card_pair (Ne.symm hn)]
  apply card_le_card
  intro j hj
  rcases mem_insert.mp hj with rfl | he
  · exact mem_filter.mpr ⟨mem_fibre.mpr rfl,ha⟩
  rw [mem_singleton.mp he]
  exact mem_filter.mpr ⟨mem_fibre.mpr (through_same _),active_seam hg ha hn⟩

lemma retained_high (hg : Stable v (kernel v π) W G) {x : Fin s} (hx : x ∈ W) :
    (retained v π G x).card = freq v x := by
  rw [retained,filter_true_of_mem (fun i hi => active_branch hg
    (hg.keep i (by rw [mem_fibre.mp hi]; exact hx)))]
  rfl

lemma active_avoid (π : Shuffle m) (h : ∀ x, 2 ≤ freq v x) (hW : ∀ x ∈ W, 3 ≤ freq v x)
    (hi : i ∉ hits v π (marked v (kernel v π) W))
    (hj : mate π i ∉ hits v π (marked v (kernel v π) W)) :
    ∃ G, Stable v (kernel v π) W G ∧ ¬ active v π G i := by
  have hp := pairs_kernel v π
  by_cases ha : active v π (branches v) i
  · obtain ⟨G,hg,hn⟩ := stable_avoid hp h hW ha.1
      (fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩))
      (fun he => hj (mem_filter.mpr ⟨mem_univ _,by rw [← ha.2.2];exact he⟩))
    exact ⟨G,hg,fun hh => hn hh.1⟩
  exact ⟨_,stable_all hp h hW,ha⟩

end

end CliqueSubdivisions.Pivot
