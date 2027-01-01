module

public import CliqueSubdivisions.ShortAdvanceReady

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Short

variable {Ω I V α : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
  {H : Finset Ω} {R U : Finset I} {P : Ω → I → I} {f : I → V} {root : α → I}
  {L : V → Option α} {F : α → Finset I} {D T d h : ℕ} {a : α} {i j : I}

variable [Fintype α] [DecidableEq α]

open Advance
open Arms (rest child child_iff fibre)

theorem advance (hr : Ready D T f root P H R U L F) (hl : Layer f root P H L F a d h)
    (hd : d < T) (hk : h < (F a).card) :
    ∃ i ∈ F a, ∀ j ∈ R.erase i, ∃ (U' : Finset I) (L' : V → Option α) (F' : α → Finset I) (h' : ℕ),
      Ready D T f root P (Arms.child P H i j) (Arms.rest R i j) U' L' F' ∧
      Layer f root P (Arms.child P H i j) L' F' a d h' ∧
      (∀ b, b ≠ a → F' b = (F b).erase j) ∧
      (Arms.rest R i j).card + U.card ≤ R.card + U'.card + (if j ∈ big f U then D else 0) ∧
      (big f U).card ≤ (big f U').card + (if j ∈ big f U then D else 0) ∧
      (big f U').card ≤ (big f U).card ∧
      (∑ b, (F b).card) + (if j ∈ big f U then 1 else 0) ≤
        (∑ b, (F' b).card) + (if j ∈ U then 0 else 2) ∧
      (j ∈ clean f U → (F' a).card = (F a).card ∧ h' = h+1) ∧
      (j ∈ big f U → (F' a).card = (F a).card+1 ∧ h' = h+2) ∧
      (j ∉ U → (F a).card ≤ (F' a).card+2 ∧ (F' a).card < (F a).card ∧ h' ≤ h ∧
        (F' a).card + h < (F a).card + h') := by
  obtain ⟨S,hs,hc,h₀,h₁⟩ := hl
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have hi' := hs hi
  have hiF (b) (hb : b ≠ a) : i ∉ F b := disjoint_left.mp (hr.distinct a b hb.symm) hi'
  refine ⟨i,hi',?_⟩
  intro j hj
  by_cases hu : j ∈ U
  · obtain ⟨X,hx,hX⟩ := choose_slots hr hu
    have hxU := hx.trans ((erase_subset _ _).trans (hr.full j hu))
    have hdis := Disjoint.mono_right hxU (hr.apart a)
    have ha := add_layer hr hu hx hs hi hc h₀ h₁
    have hb := add_ready hr hi' hj hu hx hd ha
    obtain ⟨he,hf,hg⟩ := unused_counts hr (hr.live a hi') hj hu
    refine ⟨_,_,_,_,hb,ha,?_,he,hf,hg,?_,?_,?_,fun hn => (hn hu).elim⟩
    · intro b hba
      rw [inactive hba,erase_eq_of_notMem (show j ∉ F b from
        fun he => disjoint_left.mp (hr.apart b) he hu)]
    · have ht := add_total hi' hdis
      rw [ite_eq_left hu,add_zero]
      omega
    · intro hjc
      have hn : j ∉ big f U := fun h => (mem_sdiff.mp h).2 hjc
      rw [ite_eq_right hn] at hX
      have hp := card_pos.mpr ⟨i,hi'⟩
      rw [active_card hi' hdis]
      omega
    intro hjb
    rw [ite_eq_left hjb] at hX
    have hp := card_pos.mpr ⟨i,hi'⟩
    rw [active_card hi' hdis]
    omega
  have hn : j ∉ big f U := fun h => hu (mem_sdiff.mp h).1
  have ht : j ∉ clean f U := fun h => hu (mem_filter.mp h).1
  obtain ⟨h',he,he',he''⟩ := rest_layer hs hi hc j
  refine ⟨_,_,_,h',collide hr hi' hj hu,?_,?_,?_,?_,le_rfl,?_,
    fun h => (ht h).elim,fun h => (hn h).elim,
    fun _ => ⟨Arms.card_lower _ _ _,rest_smaller hi' j,he',he''⟩⟩
  · refine ⟨rest S i j,rest_mono hs i j,he,?_,?_⟩
    · exact fun _ hw _ hx => h₀ _ (child_iff.mp hw).1 _ (rest_sub _ _ _ hx)
    exact fun _ hw _ hx => h₁ _ (child_iff.mp hw).1 _ (rest_sub _ _ _ hx)
  · intro b hba
    rw [rest,erase_eq_of_notMem (hiF b hba)]
  · rw [ite_eq_right hn,add_zero]
    exact Nat.add_le_add_right (card_le_card (rest_sub _ _ _)) _
  · rw [ite_eq_right hn,add_zero]
  rw [ite_eq_right hn,add_zero,ite_eq_right hu]
  exact rest_total hr.distinct i j

end Short
end CliqueSubdivisions
