module

public import SparseColours.SurplusGreedy
public import SparseColours.SurplusSplit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Surplus

open Occ

variable {V : Type} [Fintype V] {x : Graph V} {S A B : Finset V} {u v w : V}

variable (q : ℕ) [NeZero q]

/-- The connected maximum cut bound and its strict form for positive
cost when at least four colours are available. -/
structure Bound (x : Graph V) (S : Finset V) : Prop where
  basic : S.card + q * opt q (insideSet S x) ≤ (insideSet S x).card + 1
  strict : 4 ≤ q → 0 < opt q (insideSet S x) →
    S.card + q * opt q (insideSet S x) ≤ (insideSet S x).card

lemma small (hS : S.card ≤ 1) : Bound q x S := by
  constructor <;> simp [inside_small x hS,zero_cost,hS]

lemma combine (h : Split x S A B) (he : A.card + B.card = S.card + 1)
    (ha : Bound q x A) (hb : Bound q x B) : Bound q x S := by
  have ha' := ha.basic
  have hb' := hb.basic
  constructor
  · rw [h.costs q,Nat.mul_add,h.edges,Multiset.card_add]
    omega
  intro hq hp
  rw [h.costs q] at hp
  rw [h.costs q,Nat.mul_add,h.edges,Multiset.card_add]
  by_cases hv : 0 < opt q (insideSet A x)
  · have := ha.strict hq hv
    omega
  have := hb.strict hq (by omega)
  omega

lemma low_degree (hs : Simple x) (hv : v ∈ S) (hpos : 1 ≤ deg x S v)
    (hd : deg x S v < q) (ih : Bound q x (S.erase v)) : Bound q x S := by
  have hc := erase_edges hs hv
  have hk := card_erase_add_one hv
  have hp := peel q hs hv hd
  constructor
  · rw [hp]
    have := ih.basic
    omega
  rw [hp]
  intro hq h
  have := ih.strict hq h
  omega

lemma nonzero_residue (hs : Simple x) (hv : v ∈ S) (hd : ∀ u ∈ S, q ≤ deg x S u)
    (hr : 0 < deg x S v % q) (ih : Bound q x (S.erase v)) : Bound q x S := by
  have hc := erase_edges hs hv
  have hk := card_erase_add_one hv
  have hg := greedy q hs hv
  constructor
  · have := ih.basic
    omega
  intro hq _
  have h : (S.erase v).card + q * opt q (insideSet (S.erase v) x) ≤
      (insideSet (S.erase v) x).card := by
    rcases Nat.eq_zero_or_pos (opt q (insideSet (S.erase v) x)) with h|h
    · rw [h,mul_zero,add_zero]
      refine dense_of_deg hs ?_
      intro u hu
      have h₁ := hd u (mem_erase.mp hu).2
      have h₂ := deg_loss (x:=x) (S:=S) (v:=v) (u:=u)
      omega
    exact ih.strict hq h
  omega

omit [NeZero q] in
lemma previous_residue (hq : 3 ≤ q) {d : ℕ} (hd : (d+1)%q = 0) :
    d%q + 1 = q := by
  have h := Nat.mod_lt d (by omega : 0 < q)
  have he : (d%q + 1)%q = 0 := by rw [Nat.mod_add_mod,hd]
  by_contra h'
  rw [Nat.mod_eq_of_lt (show d%q + 1 < q by omega)] at he
  omega

lemma adjacent_deletions (hq : 3 ≤ q) (hs : Simple x) (hv : v ∈ S)
    (hu : u ∈ S.erase v) (he : Adj x u v) (hr : deg x S u % q = 0)
    (ih : Bound q x ((S.erase v).erase u)) : Bound q x S := by
  have hc₁ := erase_edges hs hv
  have hc₂ := erase_edges hs hu
  have hk₁ := card_erase_add_one hv
  have hk₂ := card_erase_add_one hu
  have hg₁ := greedy q hs hv
  have hg₂ := greedy q hs hu
  have hr' := previous_residue q hq (d:=deg x (S.erase v) u) (by rw [deg_erase hv he,hr])
  have hi := ih.basic
  constructor
  · omega
  intro hq' _
  omega

/-- The proof works for all palette sizes q ≥ 3 by tracking the
remainder of the degree modulo q on a greedy extension. -/
lemma connected_bound (hq : 3 ≤ q) (hs : Simple x) (hc : Connected x S) : Bound q x S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.card ≤ 1
    · exact small q hS
    by_cases hcut : ∃ v ∈ S, ¬ Connected x (S.erase v)
    · obtain ⟨v,hv,hv'⟩ := hcut
      obtain ⟨A,hA,B,hB,ha,hb,hsplit,he⟩ := cut_pieces hc hv hv'
      exact combine q hsplit he (ih _ hA ha) (ih _ hB hb)
    push Not at hcut
    have hi (v : V) (hv : v ∈ S) := ih _ (erase_ssubset hv) (hcut _ hv)
    by_cases hlow : ∃ v ∈ S, deg x S v < q
    · obtain ⟨v,hv,hd⟩ := hlow
      exact low_degree q hs hv (connected_deg hc (by omega) hv) hd (hi _ hv)
    push Not at hlow
    by_cases hres : ∃ v ∈ S, 0 < deg x S v % q
    · obtain ⟨v,hv,hd⟩ := hres
      exact nonzero_residue q hs hv hlow hd (hi _ hv)
    push Not at hres
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
    have hH : 2 ≤ (S.erase v).card := by
      have hdeg := hlow v hv
      have h := deg_lt (x:=x) hv
      have := card_erase_add_one hv
      omega
    obtain ⟨u,hu,he,hc'⟩ := noncut_neighbor hcut hv hH
    have hr := Nat.eq_zero_of_le_zero (hres _ (mem_erase.mp hu).2)
    exact adjacent_deletions q hq hs hv hu he hr
      (ih _ (ssubset_trans (erase_ssubset hu) (erase_ssubset hv)) hc')

end SparseColours.Surplus
