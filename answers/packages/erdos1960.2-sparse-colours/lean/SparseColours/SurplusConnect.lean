module

public import SparseColours.SurplusGraph

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Surplus

open Occ

variable {V : Type} [Fintype V] {x : Graph V} {S A B : Finset V} {u v w : V}

/-- No edge of the induced graph joins A to its complement in S. -/
def ClosedPart (x : Graph V) (S A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ S, Adj x u v → v ∈ A

/-- Connectivity by the cut criterion. The empty graph satisfies the
criterion, which allows deleting a final vertex in the induction. -/
def Connected (x : Graph V) (S : Finset V) : Prop :=
  ∀ A ⊆ S, A.Nonempty → ClosedPart x S A → A = S

lemma closed_complement (h : ClosedPart x S A) : ClosedPart x S (S \ A) := by
  intro u hu v hv he
  have h₁ := mem_sdiff.mp hu
  exact mem_sdiff.mpr ⟨hv,fun h₂ => h₁.2 (h v h₂ u h₁.1 he.symm)⟩

lemma cut_of_disconnected (h : ¬ Connected x S) :
    ∃ A, A ⊂ S ∧ A.Nonempty ∧ ClosedPart x S A := by
  unfold Connected at h
  push Not at h
  obtain ⟨A,hA,hne,hc,hneq⟩ := h
  exact ⟨A,Finset.ssubset_iff_subset_ne.mpr ⟨hA,hneq⟩,hne,hc⟩

lemma part_avoiding (h : ¬ Connected x S) (v : V) :
    ∃ A, A ⊆ S ∧ A.Nonempty ∧ v ∉ A ∧ ClosedPart x S A := by
  obtain ⟨A,hA,hne,hc⟩ := cut_of_disconnected h
  by_cases hv : v ∈ A
  · exact ⟨S \ A,sdiff_subset,sdiff_nonempty.mpr hA.2,
      fun hv' => (mem_sdiff.mp hv').2 hv,closed_complement hc⟩
  exact ⟨A,hA.1,hne,hv,hc⟩

lemma connected_piece (h : Connected x S) (hv : v ∈ S) (hA : A ⊆ S.erase v)
    (hc : ClosedPart x (S.erase v) A) : Connected x (insert v A) := by
  by_contra h'
  obtain ⟨B,hB,hne,hvB,hcB⟩ := part_avoiding h' v
  have hb : B ⊆ A := by
    intro u hu
    exact (mem_insert.mp (hB hu)).resolve_left (by rintro rfl; contradiction)
  have hB' : B ⊆ S := hb.trans (hA.trans (erase_subset _ _))
  have hc' : ClosedPart x S B := by
    intro u hu w hw he
    refine hcB u hu w ?_ he
    by_cases hwv : w = v
    · exact mem_insert.mpr (.inl hwv)
    exact mem_insert.mpr (.inr (hc u (hb hu) w (mem_erase.mpr ⟨hwv,hw⟩) he))
  exact hvB ((h B hB' hne hc').symm ▸ hv)

lemma connected_deg (h : Connected x S) (hS : 2 ≤ S.card) (hv : v ∈ S) :
    1 ≤ deg x S v := by
  by_contra! hd
  have hn : ¬ (S.filter (Adj x v)).Nonempty := fun hx => by
    have hp : 0 < deg x S v := card_pos.mpr hx
    omega
  have hcl : ClosedPart x S {v} := by
    intro a ha b hb he
    rw [mem_singleton] at ha
    exact (hn ⟨b,mem_filter.mpr ⟨hb,ha ▸ he⟩⟩).elim
  have hs := h {v} (singleton_subset_iff.mpr hv) (singleton_nonempty _) hcl
  rw [← hs,card_singleton] at hS
  omega

lemma cut_inside {H D : Finset V} {a : V} (hc : Connected x H) (hu : u ∈ A)
    (hA : A ⊆ H.erase a) (hcA : ClosedPart x (H.erase a) A)
    (hD : D ⊆ H.erase u) (haD : a ∉ D) (hcD : ClosedPart x (H.erase u) D) :
    D ⊂ A := by
  have hcl : ClosedPart x H (D \ A) := by
    intro b hb c hc he
    obtain ⟨hbD,hbA⟩ := mem_sdiff.mp hb
    have hb' : b ∈ H.erase a := mem_erase.mpr
      ⟨by rintro rfl; contradiction,(mem_erase.mp (hD hbD)).2⟩
    have hc' : c ∉ A := fun hcA' => hbA (hcA c hcA' b hb' he.symm)
    have hcu : c ≠ u := fun heq => hc' (heq.symm ▸ hu)
    exact mem_sdiff.mpr ⟨hcD b hbD c (mem_erase.mpr ⟨hcu,hc⟩) he,hc'⟩
  refine ⟨?_,fun h => (mem_erase.mp (hD (h hu))).1 rfl⟩
  by_contra h
  have hh := hc (D \ A) (sdiff_subset.trans (hD.trans (erase_subset _ _)))
    (sdiff_nonempty.mpr h) hcl
  have hu' : u ∈ D \ A := hh.symm ▸ (mem_erase.mp (hA hu)).2
  exact (mem_sdiff.mp hu').2 hu

/-- When every vertex can be deleted without disconnecting the graph,
one can follow a deletion by deleting a neighbour and stay connected. -/
lemma noncut_neighbor (h₂ : ∀ w ∈ S, Connected x (S.erase w)) (hv : v ∈ S)
    (hH : 2 ≤ (S.erase v).card) :
    ∃ u ∈ S.erase v, Adj x u v ∧ Connected x ((S.erase v).erase u) := by
  let H := S.erase v
  let good := fun A : Finset V =>
    A.Nonempty ∧ ∃ a ∈ H, A ⊆ H.erase a ∧ ClosedPart x (H.erase a) A
  have hn : (H.powerset.filter good).Nonempty := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < H.card from Nat.lt_of_lt_of_le (by decide) hH)
    have hsize : 2 ≤ H.card := hH
    have he : (H.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
    exact ⟨H.erase a,mem_filter.mpr ⟨mem_powerset.mpr (erase_subset _ _),he,
      a,ha,Finset.Subset.refl _,fun _ _ _ h _ => h⟩⟩
  obtain ⟨A,hA,hmin⟩ := exists_min_image _ Finset.card hn
  obtain ⟨hne,a,ha,hsub,hcl⟩ := (mem_filter.mp hA).2
  have hvA : v ∉ A := fun hv' => (mem_erase.mp ((erase_subset _ _ (hsub hv')) : v ∈ H)).1 rfl
  have hhit : ∃ u ∈ A, Adj x u v := by
    by_contra! hno
    have hs : A ⊆ S.erase a := fun b hb => by
      obtain ⟨hb₁,hb₂⟩ := mem_erase.mp (hsub hb)
      exact mem_erase.mpr ⟨hb₁,(mem_erase.mp hb₂).2⟩
    have hc : ClosedPart x (S.erase a) A := by
      intro b hb c hc he
      have hcv : c ≠ v := fun heq => hno b hb (heq ▸ he)
      obtain ⟨hc₁,hc₂⟩ := mem_erase.mp hc
      exact hcl b hb c (mem_erase.mpr ⟨hc₁,mem_erase.mpr ⟨hcv,hc₂⟩⟩) he
    have ha' := mem_erase.mp ha
    have hh := h₂ a ha'.2 A hs hne hc
    exact hvA (hh.symm ▸ mem_erase.mpr ⟨ha'.1.symm,hv⟩)
  obtain ⟨u,hu,he⟩ := hhit
  have huH := (mem_erase.mp (hsub hu)).2
  refine ⟨u,huH,he,?_⟩
  by_contra h
  obtain ⟨D,hD,hD',haD,hclD⟩ := part_avoiding h a
  have hd := cut_inside (h₂ v hv) hu hsub hcl hD haD hclD
  have hh := hmin D (mem_filter.mpr ⟨mem_powerset.mpr (hD.trans (erase_subset _ _)),
    hD',u,huH,hD,hclD⟩)
  exact (not_le_of_gt (card_lt_card hd)) hh

end SparseColours.Surplus
