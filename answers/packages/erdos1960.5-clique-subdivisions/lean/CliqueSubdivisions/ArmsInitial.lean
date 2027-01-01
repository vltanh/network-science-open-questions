module

public import CliqueSubdivisions.ArmsBudget

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {Ω I V α : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
  [Fintype α]
variable {H : Finset Ω} {R : Finset I} {M : Ω → I → I}
variable {f : I → V} {root : α → I} {D k : ℕ}

def reserved (f : I → V) (root : α → I) :=
  univ.biUnion fun a => fibre f (f (root a))

lemma mem_reserved {i : I} : i ∈ reserved f root ↔ ∃ a, f i = f (root a) := by simp [reserved]

structure Branches (D : ℕ) (f : I → V) (root : α → I) (R : Finset I) : Prop where
  full : ∀ i ∈ R, fibre f (f i) ⊆ R
  many : ∀ i ∈ R, 3 ≤ (fibre f (f i)).card
  few : ∀ i ∈ R, (fibre f (f i)).card ≤ D
  here : ∀ a, root a ∈ R
  separate : Function.Injective root

lemma start_ready (h : Law M H R) (hb : Branches D f root R) :
    Ready D f root M H R (R \ reserved f root) (fun _ => none) (fun a => {root a}) := by
  refine ⟨h,sdiff_subset,?_,?_,?_,fun _ _ => rfl,?_,fun _ => rfl,?_,?_,?_,?_⟩
  · intro i hi j hj
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨hb.full _ hi hj, ?_⟩
    rw [mem_reserved] at hn ⊢
    rw [mem_fibre] at hj
    rw [hj]
    exact hn
  · exact fun _ hi => hb.many _ (mem_sdiff.mp hi).1
  · exact fun _ hi => hb.few _ (mem_sdiff.mp hi).1
  · intro i hi a he
    exact (mem_sdiff.mp hi).2 (mem_reserved.mpr ⟨a,he⟩)
  · exact fun a => singleton_subset_iff.mpr (hb.here a)
  · intro a
    rw [disjoint_singleton_left]
    exact fun hi => (mem_sdiff.mp hi).2 (mem_reserved.mpr ⟨a,rfl⟩)
  · intro a b hab
    exact disjoint_singleton.mpr (hb.separate.ne hab)
  intro ω _ a i hi
  rw [mem_singleton.mp hi]
  exact .start

lemma start_stage (hb : Branches D f root R) :
    Stage D (Fintype.card α) R.card 0 R (R \ reserved f root) := by
  have hs : reserved f root ⊆ R := by
    intro i hi
    obtain ⟨a,ha⟩ := mem_reserved.mp hi
    exact hb.full _ (hb.here a) (mem_fibre.mpr ha)
  have hc : (reserved f root).card ≤ D * Fintype.card α := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum (fun a _ => hb.few _ (hb.here a))).trans_eq ?_
    rw [sum_const,card_univ,smul_eq_mul,mul_comm]
  refine ⟨by omega,?_⟩
  rw [card_sdiff_of_subset hs,add_zero]
  omega

private lemma choose_power {B k : ℕ} (hk : 0 < k) (hb : k^7 ≤ B) :
    ∃ l, k ≤ l ∧ l^7 ≤ B ∧ B ≤ 384*l^7 := by
  have h (a : ℕ) : a ≤ a^7 := Nat.le_self_pow (by decide) a
  let P (l : ℕ) := l^7 ≤ B
  let l := Nat.findGreatest P B
  have hl : k ≤ l := Nat.le_findGreatest (P := P) ((h k).trans hb) hb
  have hl' : P l := Nat.findGreatest_spec (P := P) ((h k).trans hb) hb
  refine ⟨l,hl,hl',?_⟩
  have he : B < (l+1)^7 := by
    by_contra h'
    have hv := not_lt.mp h'
    exact Nat.findGreatest_is_greatest (P := P) (show l < l+1 by omega)
      ((h (l+1)).trans hv) hv
  have ha : l+1 ≤ 2*l := by omega
  refine he.le.trans ((Nat.pow_le_pow_left ha _).trans ?_)
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (by norm_num)

lemma search [DecidableEq α] (hk : 65536*(D+1)^4 ≤ k) (hb : k^7 ≤ R.card)
    (ha : Fintype.card α ≤ (D+1)^2) (h : Law M H R) (hf : Branches D f root R) :
    mass H (fun ω => ¬ Routed f root (M ω)) ≤ H.card * risk D k := by
  obtain ⟨l,hl,hb,hb'⟩ := choose_power (k_pos hk) hb
  have hp := (k_pos hk).trans_le hl
  have hb₀ : 0 < R.card := lt_of_lt_of_le (by positivity) hb
  have hr := schedule hp hb₀ hb' rfl (budget (hk.trans hl) ha hb)
    (start_ready h hf) (start_stage hf) (fun _ => by simp)
  exact hr.trans (mul_le_mul_of_nonneg_left ((risk_le hp ha).trans
    (risk_decreases (k_pos hk) hl)) (by positivity))

end

end CliqueSubdivisions.Arms
