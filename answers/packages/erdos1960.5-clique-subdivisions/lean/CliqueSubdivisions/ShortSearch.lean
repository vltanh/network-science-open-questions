module

public import CliqueSubdivisions.ShortSchedule

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Short

variable {Ω I V α : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
  {H : Finset Ω} {R U : Finset I} {P : Ω → I → I} {f : I → V} {root : α → I}
  {L : V → Option α} {F : α → Finset I} {a : α} {i j : I}
variable {D A N K b T J c t k d h : ℕ} {lam τ ρ : ℝ}

open Arms (mass child rest mass_le)
variable [Fintype α] [DecidableEq α] {Y : Finset α} {E : Ω → Prop}
  {C : ℝ} {W X : ℕ}

open Arms (reserved mem_reserved fibre mem_fibre)

omit [DecidableEq α] in
lemma start_ready (hl : Arms.Law P H univ) (h : Function.Injective root)
    (h₀ : ∀ i, 2 ≤ (fibre f (f i)).card) (h₁ : ∀ i, (fibre f (f i)).card ≤ D) :
    Ready D T f root P H univ (univ \ reserved f root)
      (fun _ => none) (fun x => {root x}) := by
  refine ⟨hl,sdiff_subset,?_,fun i _ => h₀ i,fun i _ => h₁ i,fun _ _ => rfl,?_,
    fun _ => rfl,fun _ => subset_univ _,?_,?_,?_⟩
  · intro i hi j hj
    refine mem_sdiff.mpr ⟨mem_univ _,fun he => (mem_sdiff.mp hi).2 ?_⟩
    obtain ⟨a,ha⟩ := mem_reserved.mp he
    exact mem_reserved.mpr ⟨a,(mem_fibre.mp hj).symm.trans ha⟩
  · exact fun i hi a he => (mem_sdiff.mp hi).2 (mem_reserved.mpr ⟨a,he⟩)
  · intro a
    rw [disjoint_singleton_left]
    exact fun hi => (mem_sdiff.mp hi).2 (mem_reserved.mpr ⟨a,rfl⟩)
  · exact fun a b hab => disjoint_singleton.mpr (h.ne hab)
  intro ω _ a i hi
  rw [mem_singleton.mp hi]
  exact Trace.mono .start (Nat.zero_le T)

omit [DecidableEq α] in
lemma start_stage (hp : 0 < b) (root : α → I) (h₁ : ∀ i, (fibre f (f i)).card ≤ D) :
    Stage D (Fintype.card α) (Fintype.card I) (big f univ).card b 0 0 f univ
      (univ \ reserved f root) (fun x => {root x}) := by
  have h : (reserved f root).card ≤ D * Fintype.card α := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum (fun a _ => h₁ (root a))).trans_eq ?_
    rw [sum_const,card_univ,smul_eq_mul,mul_comm]
  have h' : (reserved f root).card ≤
      D*(Fintype.card α + (∑ x : α, ({root x}:Finset I).card) + 2*0) :=
    h.trans (Nat.mul_le_mul_left _ (by omega))
  have he : big f (univ \ reserved f root) = big f univ \ reserved f root := by
    ext i; simp [big,clean]; tauto
  refine ⟨by simp,fun x => ?_,?_,?_,by rw [he]; exact card_le_card sdiff_subset⟩
  · rw [card_singleton]; omega
  · exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left h' _)
  rw [he]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left h' _)

/-- Run all breadth-first searches and test all pairs of completed frontiers. -/
theorem search (hb : Budget D (Fintype.card α) (Fintype.card I) (big f univ).card b T J lam τ ρ)
    (hl : Arms.Law P H univ) (h : Function.Injective root)
    (h₀ : ∀ i, 2 ≤ (fibre f (f i)).card) (h₁ : ∀ i, (fibre f (f i)).card ≤ D) :
    mass H (fun ω => ¬ Connected T J f root (P ω)) ≤
      H.card * price (Fintype.card α) (Fintype.card I) b T J lam τ ρ := by
  refine (schedule hb rfl univ (start_ready hl h h₀ h₁)
    (start_stage hb.positive root h₁) (by simp [trials]) (by simp [Waiting])).trans_eq ?_
  rw [card_univ]
  unfold price armPrice trials
  push_cast
  ring

end Short
end CliqueSubdivisions
