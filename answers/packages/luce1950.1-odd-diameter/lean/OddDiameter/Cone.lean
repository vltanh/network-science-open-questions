module

public import OddDiameter.Sharp

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Search

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x n}

/-- The vertices below a vertex of the search tree, including the vertex itself. -/
noncomputable def cone (T : Search G x n) (v : V) : Finset V :=
  univ.filter fun z => ∃ i, T.level z = T.level v + i ∧ T.parent^[i] z = v

lemma mem_cone : z ∈ T.cone v ↔ ∃ i, T.level z = T.level v + i ∧ T.parent^[i] z = v := by
  simp only [cone, mem_filter, mem_univ, true_and]

lemma cone_self (T : Search G x n) (v : V) : v ∈ T.cone v :=
  mem_cone.mpr ⟨0, rfl, rfl⟩

lemma cone_le (hz : z ∈ T.cone v) : T.level v ≤ T.level z := by
  obtain ⟨_, h, _⟩ := mem_cone.mp hz
  omega

lemma cone_unique (hy : z ∈ T.cone y) (hv : z ∈ T.cone v) (hl : T.level y = T.level v) :
    y = v := by
  obtain ⟨i, hi, hei⟩ := mem_cone.mp hy
  obtain ⟨j, hj, hej⟩ := mem_cone.mp hv
  have : i = j := by omega
  subst j
  exact hei.symm.trans hej

lemma cone_sub (hy : y ∈ T.cone v) : T.cone y ⊆ T.cone v := by
  intro z hz
  obtain ⟨i, hi, hei⟩ := mem_cone.mp hy
  obtain ⟨j, hj, hej⟩ := mem_cone.mp hz
  exact mem_cone.mpr ⟨i+j, by omega, by rw [Function.iterate_add_apply, hej, hei]⟩

lemma cone_child (hy : y ∈ T.children v) : y ∈ T.cone v :=
  mem_cone.mpr ⟨1, next_level hy, (child.mp hy).2⟩

omit [Fintype V] in
lemma level_ancestor (h : i ≤ T.level z) : T.level (T.parent^[i] z) + i = T.level z := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    have he : z ≠ x := by intro e; subst z; have := T.start; omega
    have hp := T.earlier _ he
    rw [Function.iterate_succ_apply, ← Nat.add_assoc, ih (z := T.parent z) (by omega), hp]

lemma cone_univ (T : Search G x n) : T.cone x = univ := by
  apply eq_univ_of_forall
  intro z
  refine mem_cone.mpr ⟨T.level z, by rw [T.start, Nat.zero_add], ?_⟩
  have hp := T.found (T.parent^[T.level z] z)
  rw [show T.level (T.parent^[T.level z] z) = 0 by
    have := T.level_ancestor (z := z) le_rfl; omega] at hp
  exact hp.zero.symm

lemma cone_split (hz : z ∈ T.cone v) (he : z ≠ v) :
    ∃ y ∈ T.children v, z ∈ T.cone y := by
  obtain ⟨i, hi, hei⟩ := mem_cone.mp hz
  cases i with
  | zero => exact False.elim (he hei)
  | succ i =>
    let y := T.parent^[i] z
    have hy : T.level y + i = T.level z := T.level_ancestor (by omega)
    have hn : y ≠ x := by intro e; rw [e, T.start] at hy; omega
    rw [Function.iterate_succ_apply'] at hei
    exact ⟨y, child.mpr ⟨hn, hei⟩, mem_cone.mpr ⟨i, hy.symm, rfl⟩⟩

lemma cone_only (hz : z ∈ T.cone y) (hw : z ∈ T.cone w)
    (hy : y ∈ T.children v) (he : w ∈ T.children v) : y = w :=
  cone_unique hz hw ((next_level hy).trans (next_level he).symm)

lemma cone_sum {R : Type*} [AddCommMonoid R] (T : Search G x n) (v : V) (f : V → R) :
    ∑ z ∈ T.cone v, f z = f v + ∑ y ∈ T.children v, ∑ z ∈ T.cone y, f z := by
  unfold cone
  simp_rw [sum_filter]
  rw [sum_comm (s := T.children v), show f v = ∑ z, if z = v then f z else 0 by simp,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  simp_rw [← mem_cone]
  by_cases he : z = v
  · subst z
    rw [ite_eq_left (T.cone_self _), ite_eq_left rfl, sum_eq_zero, add_zero]
    intro y hy
    exact ite_eq_right (by intro h; have := cone_le h; have := next_level hy; omega)
  rw [ite_eq_right he, zero_add]
  by_cases hz : z ∈ T.cone v
  · obtain ⟨u, hu, h⟩ := cone_split hz he
    rw [ite_eq_left hz, sum_eq_single_of_mem u hu, ite_eq_left h]
    intro w hw hn
    exact ite_eq_right fun hm => hn (cone_only hm h hw hu)
  rw [ite_eq_right hz]
  symm
  exact sum_eq_zero fun _ hy => ite_eq_right fun h => hz (cone_sub (cone_child hy) h)

end OddDiameter.Search
