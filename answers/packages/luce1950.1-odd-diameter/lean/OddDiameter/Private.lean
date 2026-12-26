module

public import OddDiameter.BranchCounts

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Short

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search

lemma unique_branch (hu : T.units v = 2) (ha : a ∈ T.cone v) (hw : w ∈ T.cone v)
    (ba : Branch G a) (bw : Branch G w) : a = w := by
  by_contra he
  have hs : ({a, w} : Finset V) ⊆ T.cone v := insert_subset ha (singleton_subset_iff.mpr hw)
  have hh := sum_le_sum_of_subset (f := load G) hs
  rw [sum_insert (by simp [he]), sum_singleton] at hh
  unfold units at hu
  unfold Branch at ba bw
  unfold load at hh hu
  omega

lemma forced_chain (h : Budget G (2*k+1)) (hu : T.units v = 2) (hw : w ∈ T.cone v)
    (bw : Branch G w) : Run G v w (T.level w - T.level v) := by
  induction hv : T.count v using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    by_cases he : w = v
    · subst v; rw [Nat.sub_self]; exact .stop _
    obtain ⟨z, hz, hm⟩ := cone_split hw he
    have hn : ¬ Branch G v := fun hb => he (unique_branch hu hw (T.cone_self _) bw hb)
    obtain ⟨a, ha⟩ := h.singleton hn
    have := T.subtree v hz
    rw [ha, mem_singleton] at this
    subst a
    have hh := (single_exit h ha hz).2.1
    have hr := ih (T.count z) (by rw [← hv]; exact count_lt hz) (v := z) (by omega) hm rfl
    rw [show T.level w - T.level v = T.level w - T.level z + 1 by
      have := cone_le hm; have := next_level hz; omega]
    exact .step ha hr

namespace Arms

variable {R : Root T s t b w} (A : Arms R y z a)

include A

lemma branches (hc : Branch G c) : c = b ∨ c = a ∨ c = w := by
  by_cases he : c = b
  · exact .inl he
  obtain ⟨v, hv, hm⟩ := R.group hc he
  rw [A.chosen, A.exits, mem_insert, mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact .inr (.inl (unique_branch A.front_units hm A.front hc A.fork.1.1))
  · exact .inr (.inr (unique_branch A.rear_units hm A.rear hc R.back.branch))

lemma rear_run : Run G z w (T.level w - T.level z) :=
  forced_chain R.h A.rear_units A.rear R.back.branch

lemma w_upper : T.level w ≤ 2*s+1 := by
  have := R.limit A.rear_run
  have := A.z_level
  omega

lemma w_inner : T.level w < 2*k+1 := by
  have := R.ht
  have := R.eq
  have := A.w_upper
  omega

lemma w_unused : T.unused w = 1 :=
  ((R.back_shape (A.z_level.ge.trans (cone_le A.rear)) A.w_score).2 A.w_inner).1

lemma w_zero (hu : u ∈ T.children w) : R.score u = 0 :=
  ((R.back_shape (A.z_level.ge.trans (cone_le A.rear)) A.w_score).2 A.w_inner).2.2 u hu

lemma retained (hu : u ∈ G w) (hne : u ≠ x) : u ∈ T.children w := by
  have hh : (G w \ T.children w).card = 1 := A.w_unused
  obtain ⟨v, hv⟩ := card_eq_one.mp hh
  have hx : x ∈ G w \ T.children w := mem_sdiff.mpr ⟨R.back.edge, fun h => (child.mp h).1 rfl⟩
  rw [hv, mem_singleton] at hx
  subst v
  by_contra hn
  have := mem_sdiff.mpr ⟨hu, hn⟩
  rw [hv, mem_singleton] at this
  exact hne this

lemma w_binary : Binary G w := by
  refine ⟨A.w_degree, fun u hu => ?_⟩
  by_cases he : u = x
  · subst u
    intro hx
    have := run_distance R.run hx (.stop x)
    have := R.hs
    omega
  have hc := A.retained hu he
  exact R.zero_late (by rw [next_level hc]; have := A.w_level; omega) (A.w_zero hc)

lemma private_parent :
    T.parent w ∈ T.cone z ∧ w ∈ T.children (T.parent w) := by
  apply cone_parent A.rear
  intro he
  have := A.w_level
  rw [he, A.z_level] at this
  have := R.ht
  omega

end Arms

end OddDiameter.Short
