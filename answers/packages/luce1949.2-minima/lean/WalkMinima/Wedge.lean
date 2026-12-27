module

public import WalkMinima.Estimate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace WalkMinima

variable {V : Type} [Fintype V]

theorem neighbor {G : SimpleGraph V} {i : V} (h : 2 ≤ size G i) :
    ((part G i).erase i).Nonempty := by
  apply card_pos.mp
  rw [card_erase_of_mem (by simp)]
  unfold size at h
  omega

theorem corner {G : SimpleGraph V} (bad : ¬ Paired G) :
    ∃ i j, i ≠ j ∧ ¬ G.Adj i j ∧ 3 ≤ size G i ∧
    (∀ z, size G z ≤ size G i) ∧ (∀ z ∈ part G i, z ≠ i → size G z ≤ size G j) := by
  unfold Paired at bad
  push Not at bad
  obtain ⟨x, hx⟩ := bad
  obtain ⟨i, _, hi⟩ := exists_max_image univ (size G) ⟨x, mem_univ _⟩
  have d : 3 ≤ size G i := by have := hi x (mem_univ _); omega
  obtain ⟨j, hj, best⟩ := exists_max_image _ (size G)
    (neighbor (show 2 ≤ size G i by omega))
  obtain ⟨ji, miss⟩ := mem_erase.mp hj
  exact ⟨i, j, ji.symm, (mem_part G i j).mp miss, d, fun z => hi z (mem_univ _),
    fun z hz ne => best z (mem_erase.mpr ⟨ne, hz⟩)⟩

theorem incident {G : SimpleGraph V} {m : ℕ} (b : Budget G m) {i j : V} (ne : i ≠ j) :
    size G i + size G j ≤ (m : ℤ) + 3 := by
  let s := Gᶜ.incidenceFinset i
  let t := Gᶜ.incidenceFinset j
  have a : #(s ∪ t) ≤ m := by
    rw [← show #Gᶜ.edgeFinset = m from b]
    exact card_le_card (union_subset (Gᶜ.incidenceFinset_subset i) (Gᶜ.incidenceFinset_subset j))
  have d : #(s ∩ t) ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    simp only [s, t, mem_inter, SimpleGraph.mem_incidenceFinset] at he hf
    exact Sym2.eq_of_ne_mem ne he.1.2 he.2.2 hf.1.2 hf.2.2
  have h := card_union_add_card_inter s t
  rw [size_degree, size_degree, ← SimpleGraph.card_incidenceFinset_eq_degree,
    ← SimpleGraph.card_incidenceFinset_eq_degree]
  unfold s t at *
  omega

/-- Number of common forbidden successors. -/
def overlap (G : SimpleGraph V) (i j : V) : ℤ := #(part G i ∩ part G j)

/-- Row sum of the square of the forbidden relation. -/
def weight (G : SimpleGraph V) (i : V) : ℤ := ∑ z ∈ part G i, size G z

theorem two_steps (G : SimpleGraph V) (i j : V) :
    walks G 2 i j = (Fintype.card V : ℤ) - size G i - size G j + overlap G i j := by
  have col : (∑ z, walks G 1 z j) = (Fintype.card V : ℤ) - size G j := by
    have h := loss_zero G j
    rw [loss, zero_add, pow_one] at h
    omega
  have row : size G i - ∑ z ∈ part G i, walks G 1 z j = overlap G i j := by
    have a : size G i = ∑ _ ∈ part G i, (1 : ℤ) := by simp [size]
    have b : overlap G i j = ∑ _ ∈ (part G i).filter (fun z => ¬ G.Adj j z), (1 : ℤ) := by
      have e : part G i ∩ part G j = (part G i).filter (fun z => ¬ G.Adj j z) := by
        ext; simp
      simp [overlap, e]
    rw [a, b, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    rw [walk_one, G.adj_comm z j]
    by_cases h : G.Adj j z <;> simp [h]
  rw [show (2 : ℕ) = 1 + 1 from rfl, split_step, col]
  omega

theorem cube_value (G : SimpleGraph V) (i j : V) :
    let N : ℤ := Fintype.card V
    walks G 3 i j = N ^ 2 - (size G i + size G j) * N - total G +
      size G i * size G j + weight G i + weight G j - ∑ z ∈ part G i, overlap G z j := by
  have a : (∑ z, size G z * walks G 1 z j) = total G - weight G j := by
    rw [weight, part, sum_filter, total, ← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    rw [walk_one, G.adj_comm z j]
    by_cases h : G.Adj j z <;> simp [h]
  have h := loss_step G 0 j
  rw [loss_zero, zero_add, a, loss] at h
  change (Fintype.card V : ℤ) ^ 2 - (∑ z, walks G 2 z j) = _ at h
  rw [show (3 : ℕ) = 2 + 1 from rfl, split_step]
  have bc : (∑ z ∈ part G i, walks G 2 z j) = size G i * Fintype.card V - weight G i -
      size G i * size G j + ∑ z ∈ part G i, overlap G z j := by
    simp_rw [two_steps]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    rfl
  rw [bc]
  dsimp only
  linarith only [h]

end WalkMinima
