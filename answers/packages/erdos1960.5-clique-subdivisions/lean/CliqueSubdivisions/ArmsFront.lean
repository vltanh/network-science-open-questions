module

public import CliqueSubdivisions.ArmsGaps

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {Ω I V α : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
variable {H : Finset Ω} {R U : Finset I} {M : Ω → I → I}
variable {f : I → V} {root : α → I} {P : I → I}
variable {L : V → Option α} {a : α} {D : ℕ} {F : α → Finset I}

def fibre (f : I → V) (v : V) := univ.filter fun i => f i = v

omit [DecidableEq I] in
@[simp] lemma mem_fibre {v : V} {i : I} : i ∈ fibre f v ↔ f i = v := by simp [fibre]

/-- The terminal stub can be any stub of the last discovered vertex. -/
inductive Trace (f : I → V) (root : α → I) (P : I → I) (L : V → Option α)
    (a : α) : I → Prop
  | start : Trace f root P L a (root a)
  | next {i j : I} (pre : Trace f root P L a i)
      (he : L (f (P i)) = some a) (hj : f j = f (P i)) : Trace f root P L a j

omit [DecidableEq I] [DecidableEq V] [Fintype I] in
lemma Trace.extend {L' : V → Option α} {i : I}
    (h : Trace f root P L a i) (he : ∀ v b, L v = some b → L' v = some b) :
    Trace f root P L' a i := by
  induction h with
  | start => exact .start
  | next _ hv hj ih => exact .next ih (he _ _ hv) hj

def Routed (f : I → V) (root : α → I) (P : I → I) : Prop :=
  ∃ L : V → Option α, (∀ a, L (f (root a)) = none) ∧ ∀ a b, a ≠ b →
    ∃ i, Trace f root P L a i ∧ Trace f root P L b (P i)

structure Ready (D : ℕ) (f : I → V) (root : α → I) (M : Ω → I → I)
    (H : Finset Ω) (R U : Finset I) (L : V → Option α) (F : α → Finset I) : Prop where
  law : Law M H R
  sub : U ⊆ R
  full : ∀ i ∈ U, fibre f (f i) ⊆ U
  many : ∀ i ∈ U, 3 ≤ (fibre f (f i)).card
  few : ∀ i ∈ U, (fibre f (f i)).card ≤ D
  blank : ∀ i ∈ U, L (f i) = none
  fresh : ∀ i ∈ U, ∀ a, f i ≠ f (root a)
  clear : ∀ a, L (f (root a)) = none
  live : ∀ a, F a ⊆ R
  apart : ∀ a, Disjoint (F a) U
  distinct : ∀ a b, a ≠ b → Disjoint (F a) (F b)
  reached : ∀ ω ∈ H, ∀ a, ∀ i ∈ F a, Trace f root (M ω) L a i

omit [Fintype I] in
private lemma stays (s : Finset I) (i j : I) : rest s i j ⊆ s :=
  (erase_subset _ _).trans (erase_subset _ _)

lemma Ready.collide (h : Ready D f root M H R U L F)
    {i j : I} (hi : i ∈ R) (hj : j ∈ R.erase i) (hiU : i ∉ U) (hjU : j ∉ U) :
    Ready D f root M (child M H i j) (rest R i j) U L (fun a => rest (F a) i j) := by
  refine ⟨h.law.child_law hi hj, subset_erase.mpr ⟨subset_erase.mpr ⟨h.sub,hiU⟩,hjU⟩,
    h.full,h.many,h.few,h.blank,h.fresh,h.clear,?_,?_,?_,?_⟩
  · exact fun b => erase_subset_erase _ (erase_subset_erase _ (h.live b))
  · exact fun b => Disjoint.mono_left (stays _ _ _) (h.apart b)
  · exact fun b c hbc => Disjoint.mono (stays _ _ _) (stays _ _ _) (h.distinct b c hbc)
  exact fun ω hω b k hk => h.reached _ (child_iff.mp hω).1 _ k (stays _ _ _ hk)

variable [DecidableEq α]

def grow (f : I → V) (F : α → Finset I) (a : α) (i j : I) (b : α) :=
  if b = a then ((F a).erase i) ∪ ((fibre f (f j)).erase j) else F b

lemma Ready.expand (h : Ready D f root M H R U L F) {i j : I}
    (hi : i ∈ F a) (hj : j ∈ R.erase i) (hjU : j ∈ U) :
    Ready D f root M (child M H i j) (rest R i j) (U \ fibre f (f j))
      (Function.update L (f j) (some a)) (grow f F a i j) := by
  have hiR := h.live a hi
  have hiU := disjoint_left.mp (h.apart a) hi
  have hF := h.full j hjU
  have hFU (b : α) : j ∉ F b := fun he => disjoint_left.mp (h.apart b) he hjU
  have hfree (b : α) : Disjoint (F b) (fibre f (f j)) :=
    Disjoint.mono_right hF (h.apart b)
  have hExt (v : V) (b : α) (he : L v = some b) :
      Function.update L (f j) (some a) v = some b := by
    have hv : v ≠ f j := by
      rintro rfl
      rw [h.blank _ hjU] at he
      contradiction
    rw [Function.update_of_ne hv,he]
  refine ⟨h.law.child_law hiR hj,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    obtain ⟨hk,hne⟩ := mem_sdiff.mp hk
    exact rest_iff.mpr ⟨fun h => hne (mem_fibre.mpr (congrArg f h)),fun h => hiU (h ▸ hk),h.sub hk⟩
  · intro k hk l hl
    obtain ⟨hk,hne⟩ := mem_sdiff.mp hk
    refine mem_sdiff.mpr ⟨h.full _ hk hl,fun he => hne ?_⟩
    rw [mem_fibre] at hl he ⊢
    exact hl.symm.trans he
  · exact fun _ hk => h.many _ (mem_sdiff.mp hk).1
  · exact fun _ hk => h.few _ (mem_sdiff.mp hk).1
  · intro k hk
    obtain ⟨hk,hne⟩ := mem_sdiff.mp hk
    rw [Function.update_of_ne (mt mem_fibre.mpr hne),h.blank _ hk]
  · exact fun _ hk => h.fresh _ (mem_sdiff.mp hk).1
  · intro b
    rw [Function.update_of_ne (h.fresh _ hjU b).symm,h.clear]
  · intro b k hk
    unfold grow at hk
    split at hk
    · rcases mem_union.mp hk with h₁ | h₂
      · obtain ⟨hne,hk⟩ := mem_erase.mp h₁
        exact rest_iff.mpr ⟨fun h => hFU a (h ▸ hk),hne,h.live a hk⟩
      obtain ⟨hne,hk⟩ := mem_erase.mp h₂
      exact rest_iff.mpr ⟨hne,fun h => hiU (h ▸ hF hk),h.sub (hF hk)⟩
    rename_i hb
    exact rest_iff.mpr ⟨fun h => hFU b (h ▸ hk),fun he =>
      disjoint_left.mp (h.distinct b a hb) hk (he.symm ▸ hi),h.live b hk⟩
  · intro b
    rw [disjoint_left]
    intro k hk hk'
    obtain ⟨hu,hne⟩ := mem_sdiff.mp hk'
    unfold grow at hk
    split at hk
    · rcases mem_union.mp hk with h₁ | h₂
      · exact disjoint_left.mp (h.apart a) (mem_erase.mp h₁).2 hu
      exact hne (mem_erase.mp h₂).2
    exact disjoint_left.mp (h.apart b) hk hu
  · intro b c hbc
    by_cases hb : b = a
    · subst b
      rw [grow,grow,ite_eq_left rfl,ite_eq_right hbc.symm,disjoint_union_left]
      exact ⟨Disjoint.mono_left (erase_subset _ _) (h.distinct _ _ hbc),
        Disjoint.mono_left (erase_subset _ _) (hfree c).symm⟩
    by_cases hc : c = a
    · subst c
      rw [grow,grow,ite_eq_right hb,ite_eq_left rfl,disjoint_union_right]
      exact ⟨Disjoint.mono_right (erase_subset _ _) (h.distinct _ _ hbc),
        Disjoint.mono_right (erase_subset _ _) (hfree b)⟩
    rw [grow,grow,ite_eq_right hb,ite_eq_right hc]
    exact h.distinct _ _ hbc
  intro ω hω b k hk
  obtain ⟨hω,he⟩ := child_iff.mp hω
  by_cases hb : b = a
  · subst b
    rw [grow,ite_eq_left rfl] at hk
    rcases mem_union.mp hk with h₁ | h₂
    · exact (h.reached ω hω _ _ (mem_erase.mp h₁).2).extend hExt
    refine Trace.next ((h.reached ω hω _ _ hi).extend hExt) ?_ ?_
    · rw [he,Function.update_self]
    rw [he]
    exact mem_fibre.mp (mem_erase.mp h₂).2
  rw [grow,ite_eq_right hb] at hk
  exact (h.reached ω hω _ _ hk).extend hExt

lemma Ready.grow_size (h : Ready D f root M H R U L F) {i j : I}
    (hi : i ∈ F a) (hj : j ∈ U) (b : α) :
    (F b).card + (if b = a then 1 else 0) ≤ (grow f F a i j b).card := by
  by_cases hb : b = a
  · subst b
    have hd := Disjoint.mono_right (h.full _ hj) (h.apart a)
    rw [grow,ite_eq_left rfl,ite_eq_left rfl,card_union_of_disjoint
      (Disjoint.mono (erase_subset _ _) (erase_subset _ _) hd),card_erase_of_mem hi,
      card_erase_of_mem (mem_fibre.mpr rfl)]
    have := h.many _ hj
    omega
  simp [grow,hb]

lemma Ready.step (h : Ready D f root M H R U L F) {i j : I}
    (hi : i ∈ F a) (hj : j ∈ R.erase i) :
    ∃ U' L' F', Ready D f root M (child M H i j) (rest R i j) U' L' F' ∧
      U.card ≤ U'.card + D ∧ ∀ b, (F b).card + (if b = a then 1 else 0) ≤
        (F' b).card + 3 * (if j ∈ U then 0 else 1) := by
  by_cases hj' : j ∈ U
  · refine ⟨_,_,_,h.expand hi hj hj', ?_, ?_⟩
    · rw [card_sdiff_of_subset (h.full _ hj')]
      have := h.few _ hj'
      omega
    intro b
    rw [ite_eq_left hj', mul_zero, add_zero]
    exact h.grow_size hi hj' b
  refine ⟨_,_,_,h.collide (h.live a hi) hj (disjoint_left.mp (h.apart a) hi) hj', by omega, ?_⟩
  intro b
  rw [ite_eq_right hj']
  have := card_lower (F b) i j
  split <;> omega

end

end CliqueSubdivisions.Arms
