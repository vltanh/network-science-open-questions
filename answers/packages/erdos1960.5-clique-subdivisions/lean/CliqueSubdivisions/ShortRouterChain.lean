module

public import CliqueSubdivisions.ShortRouterPassage

@[expose] public section

namespace CliqueSubdivisions.Short

open Finset Arms
open scoped BigOperators Classical

noncomputable section

variable {I V α : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
  {U : Finset I} {f : I → V} {P : I → I} {i j : I} {t : ℕ}

/-- Only the untouched degree-two vertices can be internal to a link. -/
def restricted (f : I → V) (U : Finset I) (i : I) :=
  if i ∈ U then Arms.through f i else i

lemma restricted_fixed (f : I → V) (hi : i ∉ U) : restricted f U i = i :=
  ite_eq_right hi

lemma restricted_seam (hu : ∀ i ∈ U, fibre f (f i) ⊆ U) :
    Seam (restricted f U) f := by
  have hs := through_seam f
  constructor
  · intro i
    by_cases hi : i ∈ U
    · have hj : Arms.through f i ∈ U := hu i hi (mem_fibre.mpr (hs.same i))
      rw [show restricted f U i = Arms.through f i from ite_eq_left hi,
        restricted,ite_eq_left hj,hs.back]
    rw [restricted_fixed f hi,restricted_fixed f hi]
  · intro i
    rw [restricted]
    split
    · exact hs.same _
    rfl
  intro i hi
  by_cases hm : i ∈ U
  · rw [restricted,ite_eq_left hm] at hi ⊢
    exact hs.low _ hi
  exact (hi (restricted_fixed _ hm)).elim

lemma Link.chain (h : Link P (Arms.through f) (clean f U) i j t) :
    ∃ d < t, Chain P (restricted f U) d i j := by
  induction h with
  | direct he =>
    subst_vars
    exact ⟨0,by omega,.edge _⟩
  | @step i j t hz _ ih =>
    obtain ⟨d,hd,hchain⟩ := ih
    obtain ⟨hu,hc⟩ := mem_filter.mp hz
    have he : restricted f U (P i) = Arms.through f (P i) := ite_eq_left hu
    have ht : Arms.through f (P i) ≠ P i := fun eq => (through_eq _).mp eq hc
    exact ⟨d+1,by omega,.cons (by rw [he];exact ht) (by rw [he]; exact hchain)⟩

variable {s : ℕ} {g : I → Fin s} {τ : I → I} {G : SimpleGraph (Fin s)}
  {A : Fin s → Prop} {L : Fin s → Option α} {a b : α} {tagged : I → Option α}

omit [Fintype I] [DecidableEq I] in
lemma chain_passage (h : Seam τ g) (hp : Function.Involutive P)
    (hedge : ∀ i, g i = g (P i) ∨ G.Adj (g i) (g (P i)))
    {x y : I} (hx : tagged x = some a) (hy : tagged y = some b) (hτ : τ y = y)
    (hcol : ∀ v, (extendLabel P τ g tagged L v = some a ∨
      extendLabel P τ g tagged L v = some b) → A v)
    (hend : A (g y)) {n : ℕ} (hc : Chain P τ n i y)
    (hprev : Reaches P τ (P i) x) (hi : A (g i)) :
    Passage G A (n+1) (g i) (g y) := by
  induction hc with
  | edge i => exact .next (.start hi) (hedge _) hend
  | @cons n i y hne hs ih =>
    have ha := hcol (g (P i)) (extend_low h hne hprev ⟨hτ,n,hs⟩ hx hy L)
    have h₁ : Passage G A 1 (g i) (g (P i)) := .next (.start hi) (hedge _) ha
    have h₂ : Reaches P τ (P (τ (P i))) x := by
      obtain ⟨hx',k,hk⟩ := hprev
      refine ⟨hx',k+1,.cons ?_ ?_⟩
      · rw [hp,h.back]; exact hne.symm
      rw [hp,h.back]
      exact hk
    have h₃ := ih hy hτ hend h₂ (by rw [h.same]; exact ha)
    rw [h.same] at h₃
    rw [Nat.add_comm (n+1) 1]
    exact h₁.join h₃

lemma link_passage (hu : ∀ i ∈ U, fibre g (g i) ⊆ U) (hp : Function.Involutive P)
    (hedge : ∀ i, g i = g (P i) ∨ G.Adj (g i) (g (P i)))
    (hi : i ∉ U) (hj : j ∉ U) (hx : tagged i = some a) (hy : tagged j = some b)
    (hcol : ∀ v, (extendLabel P (restricted g U) g tagged L v = some a ∨
      extendLabel P (restricted g U) g tagged L v = some b) → A v)
    (hstart : A (g i)) (hend : A (g j))
    (h : Link P (Arms.through g) (clean g U) i j t) :
    Passage G A t (g i) (g j) := by
  obtain ⟨k,hk,hc⟩ := h.chain
  exact (chain_passage (restricted_seam hu) hp hedge hx hy (restricted_fixed g hj) hcol hend hc
    ⟨restricted_fixed g hi,0,by simpa only [hp i] using
      (Chain.edge (τ := restricted g U) (P := P) (P i))⟩ hstart).mono hk

end

end CliqueSubdivisions.Short
