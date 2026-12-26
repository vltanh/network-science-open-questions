module

public import OddDiameter.Arms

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

lemma y_child : y ∈ T.children b := (R.mem_free.mp A.free).1

lemma z_child : z ∈ T.children b := by rw [A.chosen, A.exits]; simp

lemma y_level : T.level y = s+1 := R.child_depth A.y_child

lemma z_level : T.level z = s+1 := R.child_depth A.z_child

lemma w_score : R.score w ≤ 2 := (R.down A.z_level.ge A.rear R.back.branch).trans A.score.le

lemma w_level : s+t ≤ T.level w := (R.back_shape (A.z_level.ge.trans (cone_le A.rear)) A.w_score).1

lemma separate (hy : v ∈ T.cone y) (hz : v ∈ T.cone z) : False :=
  A.ne (cone_only hy hz A.y_child A.z_child)

lemma a_zero : R.score a = 0 := R.zero_cone A.y_level.ge (R.mem_free.mp A.free).2 A.front

lemma front_units : T.units y = 2 := by
  have hu := (through_run R.h A.run A.fork.1.1 A.front).2.1
  rw [hu]
  exact R.zero_mid (by rw [A.depth]; have := R.ht; omega) A.depth.le A.a_zero

lemma rear_units : T.units z = 2 := by
  have ht := R.ht
  have hz := A.z_level
  have hw := A.w_level
  have he : w ≠ z := by intro h; rw [h] at hw; omega
  obtain ⟨v, hv, hm⟩ := cone_split A.rear he
  obtain ⟨u, hu⟩ := R.h.singleton (A.binary.2 z (T.subtree b A.z_child))
  have heu := T.subtree z hv
  rw [hu, mem_singleton] at heu
  subst u
  have h₀ := (single_exit R.h hu hv).2.1
  have h₁ := next_level hv
  have h₂ := R.head_floor hz
  have h₃ := R.child_le hz.ge hv
  have h₄ := R.mid_floor (by omega) (by omega : T.level v ≤ s+t)
  have h₅ := units_two hm R.back.branch
  have hn : w ≠ v := by intro h; rw [h] at hw; omega
  obtain ⟨c, hc, hmc⟩ := cone_split hm hn
  have h₆ := R.paid_score (by rw [next_level hc]; omega) hmc
  have h₇ := R.child_le (by omega) hc
  have h₈ := A.score
  omega

lemma excess_three : excess G = 3 := by
  have h := R.units
  have h₀ : T.unused b = 0 := by
    have := T.slots b
    rw [A.chosen] at this
    omega
  rw [units_recur R.h, h₀, A.chosen, A.exits, sum_insert (by simp [A.ne]), sum_singleton,
    A.front_units, A.rear_units] at h
  omega

lemma order : Fintype.card V = 4*k+3 := by
  have h := R.count
  rw [T.count_recur b, A.chosen, A.exits, sum_insert (by simp [A.ne]), sum_singleton] at h
  have hw : w ∉ T.cone y := fun he => A.separate he A.rear
  have h₁ := R.score_head A.y_level
  have h₂ := R.score_head A.z_level
  rw [(R.mem_free.mp A.free).2, A.front_units, R.outside hw, Nat.cast_ofNat] at h₁
  rw [A.score, A.rear_units, R.inside A.rear, Nat.cast_ofNat] at h₂
  omega

lemma w_degree : (G w).card = 2 := by
  have hlo := R.back.branch
  have hhi := le_trans (T.units_degree w) (units_le A.rear)
  exact le_antisymm (hhi.trans A.rear_units.le) hlo

end Arms

end OddDiameter.Short
