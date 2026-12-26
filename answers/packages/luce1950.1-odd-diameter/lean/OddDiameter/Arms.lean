module

public import OddDiameter.CompareShort

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Short

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search

/-- The two subtrees from a binary terminal. The first contains a fork, the second the predecessor. -/
structure Arms (R : Root T s t b w) (y z a : V) : Prop where
  binary : Binary G b
  chosen : T.children b = G b
  exits : G b = {y, z}
  ne : y ≠ z
  free : y ∈ R.free
  fork : Fork G s a
  depth : T.level a = s+t
  front : a ∈ T.cone y
  run : Run G y a (t-1)
  rear : w ∈ T.cone z
  score : R.score z = 2

namespace Root

variable (R : Root T s t b w)

include R in
lemma binary_chosen (hb : Binary G b) : T.children b = G b := by
  have hh : 0 ≤ ∑ y ∈ T.children b, R.score y :=
    sum_nonneg fun _ hy => R.nonneg (R.child_depth hy).ge
  have := R.centre_total
  have := R.centre_floor
  have := hb.1
  exact all_children (by omega)

lemma free_fork (hb : Binary G b) (hy : y ∈ R.free) :
    ∃ a, Fork G s a ∧ T.level a = s+t ∧ a ∈ T.cone y ∧ Run G y a (t-1) := by
  obtain ⟨u, hu⟩ := R.h.singleton (hb.2 _ (T.subtree _ (R.mem_free.mp hy).1))
  obtain ⟨a, ha, hr, hf, hl⟩ := R.free_path hy (by rw [hu]; exact mem_singleton_self u)
  have := R.ht
  refine ⟨a, hf, hl, ha, ?_⟩
  rw [show t-1 = t-2+1 by omega]
  exact .step hu hr

lemma arms (hb : Binary G b) : ∃ y z a, Arms R y z a := by
  have hh := R.binary_chosen hb
  have hn : w ≠ b := by
    intro e
    have := R.paid
    rw [e] at this
    have := T.slots b
    rw [hh] at this
    omega
  obtain ⟨z, hz, hw⟩ := R.group R.back.branch hn
  have hp := R.paid_score (R.child_depth hz).ge hw
  obtain ⟨y, hy⟩ := R.choose_free
  have he : y ≠ z := by intro e; have := (R.mem_free.mp hy).2; rw [e] at this; omega
  have hk : G b = {y, z} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (T.subtree _ (R.mem_free.mp hy).1) (singleton_subset_iff.mpr (T.subtree _ hz))
    · simp [he, hb.1]
  have hs := R.centre_total
  rw [hh, hk, sum_insert (by simp [he]), sum_singleton, (R.mem_free.mp hy).2] at hs
  have hd := hb.1
  rw [hk] at hd
  rw [hd] at hs
  have := R.centre_floor
  obtain ⟨a, ha, hl, hm, hr⟩ := R.free_fork hb hy
  exact ⟨y, z, a, hb, hh, hk, he, hy, ha, hl, hm, hr, hw, by omega⟩

end Root

end OddDiameter.Short
