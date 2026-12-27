module

public import SnowballReplay.Blocks
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

open Finset
noncomputable section

namespace SnowballReplay

/-- Number of groups still seen after erasing all identified target seeds. -/
def z (g : Rows) (s m h : ℕ) (S : People) : ℕ := (covered g s m h S).card

/-- Full observations that require an internal seed. -/
def need (g : Rows) (s m h : ℕ) (S : People) : ℕ :=
  (found g s m h S \ covered g s m h S).card

/-- Groups that have both internal seeds and external coverage. -/
def both (g : Rows) (s m h : ℕ) (S : People) : ℕ :=
  (hits (covered g s m h S) S).card

/-- Count of groups that are fully seen without any internal seed. -/
def missed (g : Rows) (s m h : ℕ) (S : People) : ℝ :=
  ((found g s m h S \ hits (found g s m h S) S).card : ℝ)

/-- Inverse probability weighting of every target with an initial member. -/
def simplified (g : Rows) (s m h : ℕ) (p : ℝ) (S : People) : ℝ :=
  (hits (found g s m h S) S).card / hitChance p m

/-- Give externally covered groups weight one and weight the remaining
observations by the reciprocal hit probability. -/
def estimate (g : Rows) (s m h : ℕ) (p : ℝ) (S : People) : ℝ :=
  (z g s m h S : ℝ) + (need g s m h S : ℝ) / hitChance p m

variable {g : Rows} {s m h : ℕ} {S V B I : People} {p : ℝ}

/-- External coverage depends only on the given outside seeds. -/
theorem fixed (ht : s ≤ h) (hV : Closed g V) (hB : B ⊆ outside (targets g s m V) V)
    (hI : I ⊆ members (targets g s m V)) :
    covered g s m h (B ∪ I) = inside (targets g s m V) (reach g h B) := by
  have hB' : B ⊆ V := Subset.trans hB sdiff_subset
  rw [covered_eq ht hV (union_subset hB' (Subset.trans hI (targets_sub g s m V))),
    outside_union hB hI]

theorem seeded (ht : s ≤ h) (hV : Closed g V) (hS : S ⊆ V) (m : ℕ) :
    hits (found g s m h S) S = hits (targets g s m V) S := by
  ext C
  rw [mem_hits, mem_hits, found_iff hV hS]
  exact ⟨fun ⟨⟨hc,_⟩,hh⟩ => ⟨hc,hh⟩, fun ⟨hc,hh⟩ => ⟨⟨hc,hit_found ht hc hh⟩,hh⟩⟩

theorem needed (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V) (hS : S ⊆ V) (m : ℕ) :
    need g s m h S = (hits (targets g s m V \ covered g s m h S) S).card := by
  unfold need
  congr 1
  ext C
  rw [detection hs ht hV hS,mem_sdiff,mem_union,mem_hits,mem_hits,mem_sdiff]
  tauto

theorem unseeded (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V) (hS : S ⊆ V) (m : ℕ) :
    missed g s m h S = (z g s m h S : ℝ) - (both g s m h S : ℝ) := by
  have e : found g s m h S \ hits (found g s m h S) S =
      covered g s m h S \ hits (covered g s m h S) S := by
    rw [seeded ht hV hS, detection hs ht hV hS]
    ext C
    simp only [mem_sdiff,mem_union,mem_hits,erasure hs ht hV hS]
    tauto
  unfold missed z both
  rw [e, card_sdiff_of_subset (hits_sub _ _), Nat.cast_sub (card_le_card (hits_sub _ _))]

/-- Conditional product law for every assignment of seeds outside the groups.
Testing arbitrary functions includes all point probabilities. -/
theorem joint (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hB : B ⊆ outside (targets g s m V) V) (p : ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    avg p (members (targets g s m V)) (fun I =>
      f (z g s m h (B ∪ I)) (need g s m h (B ∪ I)) (both g s m h (B ∪ I))) =
    binomial (hitChance p m) ((targets g s m V).card - z g s m h B)
      (fun i => binomial (hitChance p m) (z g s m h B) (f (z g s m h B) i)) := by
  have e : covered g s m h B = inside (targets g s m V) (reach g h B) := by
    simpa only [union_empty] using fixed ht hV hB (empty_subset _)
  have hr : covered g s m h B ⊆ targets g s m V := by
    rw [e]
    exact filter_subset _ _
  have hd : Disjoint B (members (targets g s m V)) :=
    disjoint_of_subset_left hB disjoint_sdiff.symm
  rw [show z g s m h B = (covered g s m h B).card from rfl,
    ← disjoint_hit_pair (targets_uniform g s m V) hr]
  refine avg_congr fun I hI => ?_
  have he := (fixed ht hV hB hI).trans e.symm
  have hS : B ∪ I ⊆ V := union_subset (Subset.trans hB sdiff_subset)
    (Subset.trans hI (targets_sub _ _ _ _))
  rw [needed hs ht hV hS,z,both,he,
    member_hits (disjoint_of_subset_right (members_mono sdiff_subset) hd),
    member_hits (disjoint_of_subset_right (members_mono hr) hd)]

end SnowballReplay
