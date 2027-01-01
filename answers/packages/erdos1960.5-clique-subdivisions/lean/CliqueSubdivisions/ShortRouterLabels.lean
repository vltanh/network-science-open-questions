module

public import CliqueSubdivisions.ShortRouterChain

@[expose] public section

namespace CliqueSubdivisions.Short

open Finset Arms
open scoped BigOperators Classical

noncomputable section

variable {I α : Type} {s T J d : ℕ} {f : I → Fin s} {P : I → I} {i : I}
  {G : SimpleGraph (Fin s)} {L : Fin s → Option α} {root : α → I}
  {A : Fin s → Prop} {a : α}

lemma trace_passage (hedge : ∀ i, f i = f (P i) ∨ G.Adj (f i) (f (P i)))
    (hr : Function.Injective root) (hL : ∀ a, L (f (root a)) = none)
    (ha : A (f (root a))) (hcol : ∀ i, L (f i) = some a → A (f i))
    (h : Trace f root P L a d i) :
    tag L f root i = some a ∧ Passage G A d (f (root a)) (f i) := by
  induction h with
  | start => exact ⟨tag_root _ _ hr _,.start ha⟩
  | wait _ ih => exact ⟨ih.1,ih.2.mono (Nat.le_succ _)⟩
  | next _ he hj ih =>
    refine ⟨tag_label hL (by rw [hj]; exact he),?_⟩
    rw [hj]
    exact .next ih.2 (hedge _) (hcol _ he)

variable [DecidableEq I] [Fintype I]

lemma bounded_labels (hp : Function.Involutive P)
    (hedge : ∀ i, f i = f (P i) ∨ G.Adj (f i) (f (P i)))
    (hr : Function.Injective root) (h : Connected T J f root P) :
    ∃ L' : Fin s → Option α, (∀ a, L' (f (root a)) = none) ∧ ∀ a b, a ≠ b →
      Passage G (Admit L' (f ∘ root) a b) (2*T+J+1) (f (root a)) (f (root b)) := by
  obtain ⟨U,L,hu,hfree,hroot,hL,hpair⟩ := h
  let L' := extendLabel P (restricted f U) f (tag L f root) L
  have hs := restricted_seam hu
  have hl (i : I) (hi : i ∉ U) : L' (f i) = L (f i) :=
    extend_branch hs (restricted_fixed f hi) P _ _
  have hcol (i : I) (a : α) (he : L (f i) = some a) : L' (f i) = some a := by
    have hi : i ∉ U := fun hm => by rw [hfree _ hm] at he; contradiction
    exact (hl i hi).trans he
  refine ⟨L',?_,?_⟩
  · intro a
    exact (hl _ (fun hm => hroot (root a) hm a rfl)).trans (hL a)
  intro a b hab
  obtain ⟨i,j,hi,hj,h₁,h₂,hlink⟩ := hpair a b hab
  let A := Admit L' (f ∘ root) a b
  obtain ⟨hx,ha⟩ := trace_passage (A := A) hedge hr hL (Or.inl rfl)
    (fun i he => Or.inr (Or.inr (Or.inl (hcol _ _ he)))) h₁
  obtain ⟨hy,hb⟩ := trace_passage (A := A) hedge hr hL (Or.inr (Or.inl rfl))
    (fun i he => Or.inr (Or.inr (Or.inr (hcol _ _ he)))) h₂
  have hmid := link_passage (L := L) (A := A) hu hp hedge hi hj hx hy
    (fun _ hv => Or.inr (Or.inr hv)) ha.finish hb.finish hlink
  rw [show 2*T+J+1 = T+(J+1)+T by omega]
  exact (ha.join hmid).join hb.reverse

end

end CliqueSubdivisions.Short
