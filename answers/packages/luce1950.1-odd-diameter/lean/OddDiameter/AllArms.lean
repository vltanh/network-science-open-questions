module

public import OddDiameter.TriDistance

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Short

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search

namespace Arms

variable {R : Root T s t b w} (A : Arms R y z a)

include A

lemma w_final : T.level w = 2*s+1 := by
  have := A.w_upper
  have := A.w_level
  have := A.triangle
  omega

lemma front_final : Run G y a s := by
  have hh := A.run
  rw [A.triangle, Nat.add_sub_cancel] at hh
  exact hh

lemma rear_final : Run G z w s := by
  have hh := A.rear_run
  rw [A.w_final, A.z_level, show 2*s+1-(s+1) = s by omega] at hh
  exact hh

lemma all_binary (hc : Branch G c) : Binary G c ∧ Terminal G s c := by
  rcases A.branches hc with h|h|h
  · subst c; exact ⟨A.binary, x, R.run⟩
  · subst c; exact ⟨binary_fork R.hs A.fork, y, A.front_final⟩
  · subst c; exact ⟨A.w_binary, z, A.rear_final⟩

lemma branch_count : (OddDiameter.branches G).card = 3 := by
  have hd : ∑ v ∈ OddDiameter.branches G, load G v = (OddDiameter.branches G).card := by
    rw [card_eq_sum_ones]
    apply sum_congr rfl
    intro v hv
    simp [load, (A.all_binary (mem_branches.mp hv)).1.1]
  rw [branch_load, A.excess_three] at hd
  exact hd.symm

lemma pair_from_b (hc : Branch G c) (he : b ≠ c) : ∃ u ∈ G b, Run G u c s := by
  rcases A.branches hc with h|h|h
  · exact False.elim (he h.symm)
  · subst c; exact ⟨y, T.subtree _ A.y_child, A.front_final⟩
  · subst c; exact ⟨z, T.subtree _ A.z_child, A.rear_final⟩

lemma pair (hv : Branch G v) (hc : Branch G c) (he : v ≠ c) :
    ∃ u ∈ G v, Run G u c s := by
  obtain ⟨hd, p, hp⟩ := A.all_binary hv
  obtain ⟨S, q, R'⟩ := R.root hp
  obtain ⟨y', z', a', A'⟩ := R'.arms hd
  exact A'.pair_from_b hc he

end Arms

end OddDiameter.Short
