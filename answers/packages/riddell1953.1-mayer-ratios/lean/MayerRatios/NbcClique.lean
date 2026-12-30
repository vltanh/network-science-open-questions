module

public import MayerRatios.NbcRising

@[expose] public section

namespace MayerRatios.Nbc

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {c : V → ℝ} {u v w : V} {H F : Finset (Sym2 V)}

/-- Every pair of distinct lower neighbours of a vertex is joined in the host. -/
def LowerClique (c : V → ℝ) (H : Finset (Sym2 V)) : Prop :=
  ∀ u v w, u ≠ v → c u < c w → c v < c w → s(u,w) ∈ H → s(v,w) ∈ H → s(u,v) ∈ H

private lemma lower_key (hu : c u < c w) (hv : c v < c w) :
    edgeKey c s(u,v) < edgeKey c s(u,w) := by
  rcases le_or_gt (c u) (c v) with h|h
  · rw [key_mk h,key_mk hu.le]
    exact Prod.Lex.lt_iff.mpr (.inr ⟨rfl,hv⟩)
  · rw [Sym2.eq_swap (a := u) (b := v),key_mk h.le,key_mk hu.le]
    exact Prod.Lex.lt_iff.mpr (.inl h)

private lemma two_step_active (hu : c u < c w) (hv : c v < c w)
    (eu : s(u,w) ∈ F) (ev : s(v,w) ∈ F) : Active c F s(u,v) := by
  have hu' : u ≠ w := fun h => hu.ne (congrArg c h)
  have hv' : v ≠ w := fun h => hv.ne (congrArg c h)
  have h₁ : (graph (higher c F s(u,v))).Adj u w :=
    adj_iff.mpr ⟨mem_filter.mpr ⟨eu,lower_key hu hv⟩,hu'⟩
  have h₂ : (graph (higher c F s(u,v))).Adj v w := by
    rw [Sym2.eq_swap (a := u) (b := v)]
    exact adj_iff.mpr ⟨mem_filter.mpr ⟨ev,lower_key hv hu⟩,hv'⟩
  exact active_iff.mpr (h₁.reachable.trans h₂.symm.reachable)

lemma LowerClique.unique_lower (hl : LowerClique c H) (hF : F ∈ survivors c H)
    (hu : c u < c w) (hv : c v < c w) (eu : s(u,w) ∈ F) (ev : s(v,w) ∈ F) : u = v := by
  by_contra hn
  obtain ⟨hs,_,ha⟩ := survives_iff.mp hF
  exact ha _ (hl u v w hn hu hv (hs eu) (hs ev)) (two_step_active hu hv eu ev)

section Rooted

variable {ι : Type} [Fintype ι] {t : Tree ι} {c : Option ι → ℝ}
    {H F : Finset (Sym2 (Option ι))}

private lemma survivor_rising (hc : Function.Injective c)
    (hroot : ∀ j, c none < c (some j)) (hl : LowerClique c H)
    (ht : t.mandatory ∈ survivors c H) : Rising c t := by
  suffices hm : ∀ n j, t.depth j = n → c (t.parent j) < c (some j) from fun j => hm _ j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j hn
    cases e : t.parent j with
    | none => exact hroot j
    | some k =>
      have hj := t.level_step j
      rw [e,Tree.level_some] at hj
      have hk := ih (t.depth k) (by omega) k rfl
      rcases (hc.ne (show some k ≠ some j from fun he =>
        t.parent_label_ne j (e.trans he))).lt_or_gt with h|h
      · exact h
      · have ek : s(t.parent k,some k) ∈ t.mandatory := by
          rw [Sym2.eq_swap]
          exact t.mem_mandatory k
        have ej : s(some j,some k) ∈ t.mandatory := by
          rw [← e]
          exact t.mem_mandatory j
        have he := hl.unique_lower ht hk h ek ej
        have hstep := t.level_step k
        rw [he,Tree.level_some] at hstep
        omega

lemma eligible_eq (hc : Function.Injective c) (hh : Loopless H)
    (hroot : ∀ j, c none < c (some j)) (hl : LowerClique c H) :
    #(eligible c H) = #(survivors c H) := by
  have he : (eligible c H).image Tree.mandatory = survivors c H := by
    apply Subset.antisymm (eligible_survive hc hh)
    intro F hF
    obtain ⟨hs,hconn,_⟩ := survives_iff.mp hF
    have hi : Function.Injective (fun i => c (some i)) :=
      fun _ _ h => Option.some.inj (hc h)
    obtain ⟨t,ht⟩ := Tree.exists_interval hconn hi
    have hm := ht.1
    rw [(hh.subset hs).edges] at hm
    have hcard : #t.mandatory = Fintype.card ι := by
      rw [Tree.mandatory,card_image_of_injective _ t.parentBond_inj,card_univ]
    have eq : t.mandatory = F := eq_of_subset_of_card_le hm
      ((survivor_card hc hh hF).trans hcard.symm).le
    have hr := survivor_rising (t := t) hc hroot hl (eq.symm ▸ hF)
    exact mem_image.mpr ⟨t,eligible_iff.mpr ⟨hr,hm.trans hs⟩,eq⟩
  rw [← he,card_image_of_injective _ mandatory_injective]

end Rooted

end
end MayerRatios.Nbc
