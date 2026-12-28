module

public import PseudoCuts.Transfer

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ}

theorem occupied (G : Graph V) (i : V) : #(boundary G {i}) =
    ∑ j, if j ≠ i ∧ 0 < G i j then 1 else 0 := by
  have e : boundary G {i} = univ.filter (fun j ↦ j ≠ i ∧ 0 < G i j) := by
    ext j
    simp [boundary]
  rw [e, card_filter]

theorem support_simple {r : ℕ} (h : ∀ i, degree G i = r) :
    (∀ i, r ≤ #(boundary G {i})) ↔ Simple G := by
  have eq (i : V) : r ≤ #(boundary G {i}) ↔
      ∀ j, (if j ≠ i ∧ 0 < G i j then 1 else 0) = G i j := by
    have q : #(boundary G {i}) ≤ r := (support_bound G i).trans_eq (h i)
    rw [← h i, occupied, degree]
    rw [occupied, ← h i, degree] at q
    exact ⟨fun h ↦ fun j ↦ (sum_eq_sum_iff_of_le (s := univ)
      (f := fun j ↦ if j ≠ i ∧ 0 < G i j then 1 else 0) (g := G i)
      (fun j _ ↦ by split <;> omega)).mp (le_antisymm q h) j (mem_univ _),
      fun h ↦ (sum_congr rfl fun j _ ↦ (h j).symm).le⟩
  constructor
  · intro p
    exact ⟨fun i ↦ by simpa using ((eq i).mp (p i) i).symm, fun i j ↦ by
      have a := (eq i).mp (p i) j
      split at a <;> omega⟩
  · intro p i
    refine (eq i).mpr fun j ↦ ?_
    have a := p.2 i j
    by_cases e : j = i
    · subst j
      simp [p.1]
    · split
      · omega
      · rename_i q
        exact (Nat.eq_zero_of_not_pos fun hp ↦ q ⟨e, hp⟩).symm

theorem regular_cost {r : ℕ} (hr : 3 ≤ r) (h : ∀ i, degree G i = r) :
    Cost G k ↔ Girth G ((k + (r - 2) - 1) / (r - 2)) := by
  have eq (A : Finset V) :
      ((k + (r - 2) - 1) / (r - 2)) ≤ #A ↔ 2 * #A + k ≤ ∑ i ∈ A, degree G i := by
    rw [Nat.div_le_iff_le_mul (by omega)]
    have e : (∑ i ∈ A, degree G i) = #A * r := by simp [h]
    rw [e]
    have p := congrArg (#A * ·) (Nat.sub_add_cancel (show 2 ≤ r by omega))
    rw [mul_add, mul_comm _ 2] at p
    omega
  exact ⟨fun c A hA he ↦ (eq A).mpr (c A hA he),
    fun c A hA he ↦ (eq A).mp (c A hA he)⟩

/-- Simplicity and girth in the regular case. See `cor:regular`. -/
theorem regular (r k : ℕ) (hr : 3 ≤ r) :
    ∃ C N : ℕ, ∀ (n : ℕ), N ≤ n →
      let F := graphs (fun _ : Fin n ↦ r)
      n * #(F.filter fun G ↦ ¬((Vertex G r ↔ Simple G) ∧
        (CyclicEdge G k ↔ Girth G ((k + (r - 2) - 1) / (r - 2))) ∧
        (CyclicVertex G k ↔ Girth G ((k + (r - 2) - 1) / (r - 2))))) ≤ C * #F := by
  obtain ⟨C, N, p⟩ := transfer r k
  refine ⟨C,N, fun n hn ↦ ?_⟩
  let d := fun _ : Fin n ↦ r
  have q := p d (fun _ ↦ ⟨hr, le_rfl⟩) (by simpa using hn)
  rw [Fintype.card_fin] at q
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) q
  intro G hg
  obtain ⟨h, he⟩ := mem_filter.mp hg
  refine mem_filter.mpr ⟨h, fun pred ↦ he ?_⟩
  have e (i : Fin n) : degree G i = r := congrFun (mem_graphs.mp h).2 i
  exact ⟨(pred.1 r).trans (support_simple e), pred.2.1.trans (regular_cost hr e),
    pred.2.2.trans (regular_cost hr e)⟩

end PseudoCuts
