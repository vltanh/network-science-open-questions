module

public import FiberBound.Outside

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Layer

open Incidence
open scoped BigOperators

variable {Q : Type}

variable [Fintype Q]

def agrees (f : Equiv.Perm Q → Q) (σ τ : Equiv.Perm Q) := oneIf (f σ = f τ)

def accepts (L : Finset Q) (Z : Equiv.Perm Q → Finset Q) (σ τ : Equiv.Perm Q) :=
  oneIf (Z σ = Z τ ∧ ((Z σ ∩ L).Nonempty ∨ L = ∅))

lemma blur_nonneg (J : Finset Q) (f : Equiv.Perm Q → Q) (σ τ : Equiv.Perm Q) :
    0 ≤ blur J (agrees f) σ τ :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => oneIf_nonneg _

lemma blur_le (J : Finset Q) (f : Equiv.Perm Q → Q) (σ τ : Equiv.Perm Q) :
    blur J (agrees f) σ τ ≤ 1 :=
  expect_le univ_nonempty fun _ _ => expect_le (refinements_ne _) fun _ _ =>
    expect_le (refinements_ne _) fun _ _ => oneIf_le _

lemma exact_trials {J L : Finset Q} (hl : L.card ≤ J.card)
    (hq : J.card < Fintype.card Q) (f : Equiv.Perm Q → Q)
    {α β : Equiv.Perm Q} (h : L.card = (chosen J α ∩ chosen J β).card) :
    (𝔼 π, trials J (chosen L π) (agrees f)) ≤ blur J (agrees f) α β + error J := by
  rw [← trials_blur]
  let c := blur J (agrees f) α β
  have hp (σ : Equiv.Perm Q) (hs : σ ∈ eligible J L)
      (τ : Equiv.Perm Q) (ht : τ ∈ eligible J L) :
      blur J (agrees f) σ τ ≤ c + extra J L (chosen J σ) τ := by
    by_cases he : chosen J σ ∩ chosen J τ ⊆ L
    · have hm := Finset.eq_of_subset_of_card_le he
        (card_le_card (inter_subset_inter ((mem_eligible _ _ _).mp hs)
          ((mem_eligible _ _ _).mp ht)) |>.trans' (by simp))
      rw [blur_same J (agrees f) (show (chosen J σ ∩ chosen J τ).card =
        (chosen J α ∩ chosen J β).card by rw [hm,h])]
      exact le_add_of_nonneg_right (extra_nonneg _ _ _ _)
    · exact (blur_le _ _ _ _).trans (le_add_of_nonneg_of_le (blur_nonneg _ _ _ _) (extra_large he))
  refine (trials_le _ _ hp).trans ?_
  rw [trials_add]
  have hc : trials J L (fun _ _ => c) = c := by simp [trials,expect_const (eligible_nonempty hl)]
  rw [hc]
  exact add_le_add le_rfl (extra_trials hl (chosen J) (fun _ => (card_chosen _ _).le) hq)

variable [Nonempty Q]

def selector (J : Finset Q) (Z : Equiv.Perm Q → Finset Q) (σ : Equiv.Perm Q) : Q :=
  let A := Z σ ∩ chosen J σ
  if A.Nonempty then winner (fun _ => 0) A else winner (fun _ => 0) (chosen J σ)

lemma selector_mem {J : Finset Q} (hj : J.Nonempty) (Z : Equiv.Perm Q → Finset Q)
    (σ : Equiv.Perm Q) : selector J Z σ ∈ chosen J σ := by
  dsimp only [selector]
  split
  · rename_i h
    exact (mem_inter.mp (winner_spec _ h).1).2
  · exact (winner_spec _ (show (chosen J σ).Nonempty from hj.map)).1

lemma select_edge {J L : Finset Q} (Z : Equiv.Perm Q → Finset Q)
    (σ : Equiv.Perm Q) (hs : σ ∈ eligible J L) (τ : Equiv.Perm Q) (ht : τ ∈ eligible J L) :
    accepts L Z σ τ ≤ agrees (selector J Z) σ τ + extra J L (Z σ) τ +
      extra J L (Z τ) σ + oneIf (L = ∅) := by
  have h0 : 0 ≤ agrees (selector J Z) σ τ := oneIf_nonneg _
  have h1 := extra_nonneg J L (Z σ) τ
  have h2 := extra_nonneg J L (Z τ) σ
  have h3 := oneIf_nonneg (L = ∅)
  unfold accepts
  by_cases h : Z σ = Z τ ∧ ((Z σ ∩ L).Nonempty ∨ L = ∅)
  · rw [yes h]
    obtain ⟨he,hn|hn⟩ := h
    · by_cases hσ : Z τ ∩ chosen J σ ⊆ L
      · by_cases hτ : Z σ ∩ chosen J τ ⊆ L
        · have ha : Z σ ∩ chosen J σ = Z σ ∩ L := by
            rw [← he] at hσ
            exact Subset.antisymm (subset_inter inter_subset_left hσ)
              (inter_subset_inter (by exact Subset.rfl) ((mem_eligible _ _ _).mp hs))
          have hb : Z τ ∩ chosen J τ = Z σ ∩ L := by
            rw [← he]
            exact Subset.antisymm (subset_inter inter_subset_left hτ)
              (inter_subset_inter (by exact Subset.rfl) ((mem_eligible _ _ _).mp ht))
          have eq : selector J Z σ = selector J Z τ := by simp only [selector,ha,hb,hn,ite_true]
          have hh : agrees (selector J Z) σ τ = 1 := yes eq
          linarith
        · linarith [extra_large hτ]
      · linarith [extra_large hσ]
    · rw [yes hn]
      linarith
  · rw [no h]
    linarith

lemma select_trials {J L : Finset Q} (hl : L.card ≤ J.card)
    (hq : J.card < Fintype.card Q) (Z : Equiv.Perm Q → Finset Q)
    (hz : ∀ σ, (Z σ).card ≤ J.card) :
    trials J L (accepts L Z) ≤ trials J L (agrees (selector J Z)) +
      error J + error J + oneIf (L = ∅) := by
  refine (trials_le J L (select_edge Z)).trans ?_
  rw [trials_add,trials_add,trials_add]
  have hc : trials J L (fun _ _ => oneIf (L = ∅)) = oneIf (L = ∅) :=
    by simp [trials,expect_const (eligible_nonempty hl)]
  rw [hc]
  gcongr
  · exact extra_trials hl Z hz hq
  · exact extra_reverse hl Z hz hq

lemma rotated {J L : Finset Q} (hl : L.card ≤ J.card)
    (hq : J.card < Fintype.card Q) (Z : Equiv.Perm Q → Finset Q)
    (hz : ∀ σ, (Z σ).card ≤ J.card)
    {α β : Equiv.Perm Q} (h : L.card = (chosen J α ∩ chosen J β).card) :
    (𝔼 π, trials J (chosen L π) (accepts (chosen L π) Z)) ≤
      blur J (agrees (selector J Z)) α β + 3*error J + oneIf (L = ∅) := by
  have hu (π : Equiv.Perm Q) (_ : π ∈ univ) := select_trials
    ((card_chosen L π).le.trans hl) hq Z hz
  refine (expect_le_expect hu).trans ?_
  have he (π : Equiv.Perm Q) : chosen L π = ∅ ↔ L = ∅ := by simp [chosen]
  simp only [he,expect_add_distrib,Fintype.expect_const]
  linarith [exact_trials hl hq (selector J Z) h]

end Layer

end FiberBound
