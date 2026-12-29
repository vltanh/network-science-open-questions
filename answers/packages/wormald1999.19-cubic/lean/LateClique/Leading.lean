module

public import LateClique.Counts

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {d k n m j i : ℕ} {η : ℝ}
    {S T : Finset (Fin n)} {G : Graph (Fin n)}

def sourceEvent (d k : ℕ) (Q : Graph (Fin n) → Prop) : Prop :=
  (∀ G, stopped d G → ∀ S, #S = k → smallFinish d S G → Q G) ∧
  (∀ G, stopped d G → Q G → ∀ S, S.Nonempty → separated G S →
    k < #S ∨ (#S = k ∧ smallFinish d S G))

lemma regular_source (d n : ℕ) : sourceEvent (n:=n) d (d+1) (regular d) := by
  refine ⟨fun G h S hk hs => hs.regular h.1.simple hk,?_⟩
  intro G hg hr S hS hs
  obtain ⟨v,hv⟩ := hS
  have he := cut_degree hg.1.simple hs hv
  rw [hr] at he
  have := card_pos.mpr (show S.Nonempty from ⟨v,hv⟩)
  by_cases hh : d+1 < #S
  · exact Or.inl hh
  exact Or.inr ⟨by omega,regular_cut hg.1.simple hs (by omega) hr⟩

lemma minimum_pos (n d : ℕ) : 1 ≤ minimumSize n d := by unfold minimumSize; split <;> omega

lemma minimum_le (n d : ℕ) : minimumSize n d ≤ 2 := by unfold minimumSize; split <;> omega

lemma raw_source (n : ℕ) (hd : 2 ≤ d) :
    sourceEvent (n:=n) d (minimumSize n d) (fun _ => True) := by
  refine ⟨fun _ _ _ _ _ => trivial,?_⟩
  intro G hg _ S hS hs
  by_cases h : minimumSize n d < #S
  · exact Or.inl h
  have h₁ := minimum_le n d
  have h₂ := card_pos.mpr hS
  have ht := hg.tiny hs hS (by omega)
  refine Or.inr ⟨?_,ht⟩
  have hh := ht.parity hg.1.simple
  rw [Fintype.card_fin] at hh
  by_cases he : #S = 1
  · rw [he] at hh
    rw [he,minimumSize,ite_eq_left hh]
  omega

lemma exterior_failure (hs : Simple G) (h : separated G S) (hk : #S = k)
    (hl : 1 ≤ k) (hn : 4*k ≤ n) (hbad : ¬ onePiece G Sᶜ) (η : ℝ) :
    1 ≤ remainder k η G := by
  have hc : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl,Fintype.card_fin]; omega)
  obtain ⟨T,ht,hT,hu,he⟩ := proper_side hs (separated_compl hs h) hc hbad
  rw [Fintype.card_fin] at hu
  by_cases h₁ : k < #T
  · exact short_remainder he h₁ hu η
  have hd : Disjoint S T := disjoint_left.mpr fun _ hx hy => mem_compl.mp (ht hy) hx
  have ht' := card_pos.mpr hT
  have hj := card_union_of_disjoint hd
  exact short_remainder (separated_union h he) (by omega) (by omega) η

lemma leading_iff (d k : ℕ) (G : Graph (Fin n)) :
    leadingShape d k G ↔ disconnected G ∧
      ∃ S : Finset (Fin n), #S = k ∧ smallFinish d S G ∧ onePiece G Sᶜ := by
  unfold leadingShape
  have he : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [he]

variable {Q : Graph (Fin n) → Prop}

lemma event_le (h : sourceEvent d k Q) (hs : stopped d G) (η : ℝ) :
    indicator (fun G => Q G ∧ disconnected G) G ≤
      successNumber d k G + remainder k η G := by
  have h₁ : 0 ≤ successNumber d k G := Nat.cast_nonneg _
  have h₂ := cutRemainder_nonneg k η G
  unfold indicator
  split
  · rename_i he
    obtain ⟨S,hS,hu,hg⟩ := short_cut hs.1.simple he.2
    rw [Fintype.card_fin] at hu
    rcases h.2 G hs he.1 S hS hg with hl|hh
    · exact (short_remainder hg hl hu η).trans (le_add_of_nonneg_left h₁)
    have h₃ : 1 ≤ #(successes d k G) := card_pos.mpr ⟨S,successes_mem.mpr hh⟩
    exact (show 1 ≤ successNumber d k G by unfold successNumber; exact_mod_cast h₃).trans
      (le_add_of_nonneg_right h₂)
  exact add_nonneg h₁ h₂

lemma shape_le (k d : ℕ) (Q : Graph (Fin n) → Prop) (G : Graph (Fin n)) :
    indicator (fun G => Q G ∧ leadingShape d k G) G ≤
      indicator (fun G => Q G ∧ disconnected G) G := by
  unfold indicator
  split
  · rename_i h
    rw [ite_eq_left (And.intro h.1 h.2.1)]
  split <;> norm_num

lemma leading_le (h : sourceEvent d k Q) (hs : stopped d G) (hk : 1 ≤ k)
    (hn : 4*k ≤ n) (hη : 2*(k:ℝ) ≤ η*n) :
    successNumber d k G ≤ indicator (fun G => Q G ∧ leadingShape d k G) G +
      2 * remainder k η G := by
  have h₁ := indicator_nonneg (fun G => Q G ∧ leadingShape d k G) G
  have h₂ := cutRemainder_nonneg k η G
  by_cases hS : (successes d k G).Nonempty
  · obtain ⟨S,hS⟩ := hS
    have hb := successes_bound hk hn hη hS
    obtain ⟨he,hg⟩ := successes_mem.mp hS
    by_cases hx : onePiece G Sᶜ
    · have hh : Q G ∧ leadingShape d k G :=
        ⟨h.1 G hs S he hg,(leading_iff d k G).mpr
          ⟨hg.disconnected (by omega) (by rw [Fintype.card_fin];omega),S,he,hg,hx⟩⟩
      rw [indicator,ite_eq_left hh]
      linarith
    linarith [exterior_failure hs.1.simple hg.1 he hk hn hx η]
  rw [successNumber,not_nonempty_iff_eq_empty.mp hS,card_empty,Nat.cast_zero]
  linarith

lemma shape_sandwich (h : sourceEvent d k Q) (hk : 1 ≤ k)
    (hn : 4*k ≤ n) (hη : 2*(k:ℝ) ≤ η*n) :
    finalMean (V:=Fin n) d (successNumber d k) -
      2 * finalMean (V:=Fin n) d (remainder k η) ≤
      process d (fun G => Q G ∧ leadingShape d k G) ∧
    process d (fun G => Q G ∧ leadingShape d k G) ≤
      process d (fun G => Q G ∧ disconnected G) ∧
    process d (fun G => Q G ∧ disconnected G) ≤
      finalMean (V:=Fin n) d (successNumber d k) +
      finalMean (V:=Fin n) d (remainder k η) := by
  refine ⟨?_,final_mono (fun G _ => shape_le k d Q G),?_⟩
  · rw [sub_le_iff_le_add,← final_scale]
    exact (final_mono (fun G hs => leading_le h hs hk hn hη)).trans (final_plus _ _ _).le
  rw [← final_plus]
  exact final_mono (fun G hs => event_le h hs η)

end LateClique
