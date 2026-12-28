module

public import PseudoCuts.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Finset.Powerset
@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ}

theorem entry_le (G : Graph V) (i j : V) : G i j ≤ degree G i :=
  single_le_sum (f := G i) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)

@[simp] theorem mem_graphs : G ∈ graphs d ↔ Valid G ∧ degree G = d := by
  simp only [graphs, mem_filter, mem_image, mem_univ, true_and]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  exact ⟨fun i j ↦ ⟨G i j, Nat.lt_succ_of_le (h.2 ▸ entry_le G i j)⟩, rfl⟩

theorem sum_upper {α : Type} (s : Finset α) {f : α → ℕ} {a : ℕ}
    (h : ∀ i ∈ s, f i ≤ a) : ∑ i ∈ s, f i ≤ #s * a := by
  simpa using sum_le_sum h

theorem sum_lower {α : Type} (s : Finset α) {f : α → ℕ} {a : ℕ}
    (h : ∀ i ∈ s, a ≤ f i) : #s * a ≤ ∑ i ∈ s, f i := by
  simpa using sum_le_sum h

theorem sum_mono_set {α : Type} {s t : Finset α} (h : s ⊆ t) (f : α → ℕ) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ t, f x :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ Nat.zero_le _)

theorem add_volume (G : Graph V) (U : Finset V) :
    internal G U + crossing G U = ∑ i ∈ U, degree G i := by
  unfold internal crossing degree
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ sum_add_sum_compl U (G i)

theorem cross_symm (h : Valid G) (U : Finset V) : crossing G Uᶜ = crossing G U := by
  unfold crossing
  rw [compl_compl, sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ h.1 j i

theorem boundary_disjoint (G : Graph V) (U : Finset V) : Disjoint U (boundary G U) := by
  exact disjoint_left.mpr fun x hx hx' ↦ mem_compl.mp (mem_filter.mp hx').1 hx

theorem boundary_cover (G : Graph V) (U : Finset V) :
    crossing G U = ∑ j ∈ boundary G U, ∑ i ∈ U, G i j := by
  rw [crossing, sum_comm]
  exact (sum_subset (filter_subset _ _) fun j hj hj' ↦
    sum_eq_zero fun i hi ↦ Nat.eq_zero_of_not_pos fun pos ↦
      hj' (mem_filter.mpr ⟨hj, i, hi, pos⟩)).symm

theorem boundary_bounds (h : Valid G) (U : Finset V) :
    #(boundary G U) ≤ crossing G U ∧
    crossing G U ≤ ∑ j ∈ boundary G U, degree G j := by
  rw [boundary_cover]
  constructor
  · rw [← Nat.mul_one #(boundary G U)]
    refine sum_lower _ fun j hj ↦ ?_
    obtain ⟨i, hi, hp⟩ := (mem_filter.mp hj).2
    exact hp.trans_le (single_le_sum (f := fun i ↦ G i j) (fun _ _ ↦ Nat.zero_le _) hi)
  · refine sum_le_sum fun j _ ↦ le_trans ?_ (sum_mono_set (subset_univ U) (G j))
    exact sum_le_sum fun i _ ↦ (h.1 i j).le

theorem union_internal (h : Valid G) (U : Finset V) :
    internal G U + 2 * crossing G U ≤ internal G (U ∪ boundary G U) := by
  rw [boundary_cover, two_mul, ← add_assoc]
  have hs := boundary_disjoint G U
  unfold internal
  rw [sum_union hs]
  refine Nat.add_le_add ?_ ?_
  · rw [sum_comm (s := boundary G U), ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [sum_union hs]
  · refine sum_le_sum fun j _ ↦ le_trans ?_ (sum_mono_set subset_union_left (G j))
    exact sum_le_sum fun i _ ↦ (h.1 i j).le

end PseudoCuts
