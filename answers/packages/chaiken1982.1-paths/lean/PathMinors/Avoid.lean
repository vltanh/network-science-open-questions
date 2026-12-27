module

public import PathMinors.Cycle

@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section

namespace PathMinors

variable {V R : Type} [CommRing R] [Fintype V]

/-- Simple paths that avoid every vertex in F, including at either endpoint. -/
def avoid (A : Matrix V V R) (F : Finset V) (i j : V) : R :=
  ∑ l ∈ simple i j, if ∀ x ∈ i :: l, x ∉ F then cost A i l else 0

theorem avoid_empty (A : Matrix V V R) (i j : V) : avoid A ∅ i j = paths A i j := by
  simp [avoid, paths]

theorem avoid_forbidden (A : Matrix V V R) {F : Finset V} {i : V} (h : i ∈ F) (j : V) :
    avoid A F i j = 0 := by
  simp [avoid, h]

theorem avoid_self (A : Matrix V V R) {F : Finset V} {i : V} (h : i ∉ F) :
    avoid A F i i = 1 := by
  simp [avoid, simple_self, cost, h]

theorem avoid_step [DecidableEq V] (A : Matrix V V R) {F : Finset V} {i j : V} (h : i ∉ F) (ne : i ≠ j) :
    avoid A F i j = ∑ k, A i k * avoid A (insert i F) k j := by
  rw [avoid, simple, sum_filter, split, ite_eq_right ne, zero_add]
  apply sum_congr rfl
  intro k _
  rw [avoid, mul_sum]
  apply sum_congr rfl
  intro l _
  have e : (∀ x ∈ k :: l, x ∉ insert i F) ↔ i ∉ k :: l ∧ ∀ x ∈ i :: k :: l, x ∉ F := by
    constructor
    · intro a
      refine ⟨fun m => a i m (mem_insert_self _ _), ?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl | d
      · exact h
      · exact fun hx => a x d (mem_insert_of_mem hx)
    · rintro ⟨a, b⟩ x m u
      rcases mem_insert.mp u with rfl | d
      · exact a m
      · exact b x (List.mem_cons_of_mem _ m) d
  simp only [cost, e, mul_ite, mul_zero, ite_and]
  split_ifs <;> rfl

variable {I J : Type} [Fintype I] [Fintype J]

theorem gate_mem (C : Matrix I J R) (i : I) (j : J) (l : List (Layer I J))
    (hl : l ∈ simple (src i) (dst j)) (nz : cost (network C) (src i) l ≠ 0) :
    ∃ b, gate b ∈ l := by
  cases l with
  | nil => simp [src, dst, finish] at hl
  | cons k l =>
    rcases k with (x | x) | b
    · simp [cost, src, network] at nz
    · simp [cost, src, network] at nz
    · exact ⟨b, List.mem_cons_self⟩

/-- Every linking across the layers uses distinct gates. See `lem:gates`. -/
theorem bottleneck {K : Type} [Fintype K] (C : Matrix I J R) (s : K → I) (t : K → J)
    (l : K → List (Layer I J)) (p : Routing (network C) (src ∘ s) (dst ∘ t) l) :
    Fintype.card K ≤ 2 := by
  choose b hb using fun k => gate_mem C (s k) (t k) (l k) (p.1 k).1 (p.1 k).2
  have inj : Function.Injective b := by
    intro x y e
    by_contra ne
    exact p.2 x y ne (gate (b x)) (List.mem_cons_of_mem _ (hb x))
      (List.mem_cons_of_mem _ (by rw [e]; exact hb y))
  simpa using Fintype.card_le_of_injective b inj

end PathMinors
