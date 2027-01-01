module

public import Entrance.Kernel
public import Entrance.Avoidance

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

open Avoidance

namespace Marking

variable {n k : ℕ}

private def group (x : Fin n → ℝ) (π : Fin n → Fin k) (j : Fin k) :=
  ∑ i with π i = j, x i

private theorem group_sum (x : Fin n → ℝ) (π : Fin n → Fin k) (S : Part k) :
    (∑ j ∈ S, group x π j) = ∑ i with π i ∈ S, x i := by
  have h : ∀ i ∈ univ.filter (fun i => π i ∈ S), π i ∈ S := fun _ hi => (mem_filter.mp hi).2
  rw [← sum_fiberwise_of_maps_to h x]
  apply sum_congr rfl
  intro j hj
  unfold group
  rw [filter_filter]
  exact sum_congr (filter_congr fun i _ => by
    constructor
    · intro he
      exact ⟨he.symm ▸ hj, he⟩
    · exact And.right) fun _ _ => rfl

/-- The image of independent vertex marks has the draw law on the groups. -/
private theorem image_draw (x : Fin n → ℝ) (s : ℝ) (π : Fin n → Fin k) (S : Part k) :
    weight (draw x s) (fun M => M.image π = S) = draw (group x π) s S := by
  refine invert_weights (u := fun A => weight (draw x s) (fun M => M.image π = A))
    (v := draw (group x π) s) ?_ S
  intro T
  let D := univ.filter fun i => π i ∈ Tᶜ
  have he : weight (draw x s) (fun M => M.image π ∈ T.powerset) =
      weight (draw x s) (fun M => ∀ i ∈ D, i ∉ M) := by
    apply weight_congr
    intro M
    rw [mem_powerset, image_subset_iff]
    constructor
    · exact fun h i hi him => mem_compl.mp (mem_filter.mp hi).2 (h i him)
    · intro h i him
      by_contra hn
      exact h i (mem_filter.mpr ⟨mem_univ _, mem_compl.mpr hn⟩) him
  rw [weight_fibers (draw x s) (fun M => M.image π) T.powerset, he, draw_avoid,
    ← group_sum x π Tᶜ, ← draw_subset]
  unfold weight
  rw [← univ_inter T.powerset, ← sum_ite_mem]
  apply sum_congr rfl
  intro A _
  by_cases h : A ⊆ T <;> simp [h]

private theorem grouped (x : Fin n → ℝ) (s : ℝ) (π : Fin n → Fin k) (f : ℝ → ℝ) :
    (∑ M, draw x s M * f (∑ j ∈ M.image π, group x π j)) =
      ∑ A, draw (group x π) s A * f (∑ j ∈ A, group x π j) := by
  rw [← weight_eval (draw x s) (fun M => M.image π) (fun A => f (∑ j ∈ A, group x π j))]
  simp_rw [image_draw x s π]

private theorem range_map (k : ℕ) :
    range k = (univ : Finset (Fin k)).map Fin.valEmbedding := by
  ext i
  rw [mem_range, Finset.mem_map]
  constructor
  · exact fun hi => ⟨⟨i, hi⟩, mem_univ _, rfl⟩
  · rintro ⟨j, _, rfl⟩
    exact j.isLt

private theorem draw_prefix (y : Fin k → ℝ) (s : ℝ) (f : ℝ → ℝ) (z : ℕ → ℝ)
    (hz : ∀ i : Fin k, z i.val = y i) :
    (∑ A, draw y s A * f (∑ j ∈ A, y j)) = finiteMark s f z (range k) := by
  unfold finiteMark
  refine sum_bij (fun A _ => A.map Fin.valEmbedding) ?_ ?_ ?_ ?_
  · intro A _
    rw [mem_powerset, range_map, map_subset_map]
    exact subset_univ _
  · exact fun _ _ _ _ h => map_injective _ h
  · intro B hb
    have hB : ∀ i ∈ B, i < k := fun _ hi => mem_range.mp (mem_powerset.mp hb hi)
    exact ⟨B.attachFin hB, mem_univ _, map_valEmbedding_attachFin hB⟩
  · intro A _
    rw [range_map, ← map_sdiff, prod_map, prod_map, sum_map]
    simp only [Fin.valEmbedding_apply, hz]
    unfold draw
    congr 2
    apply prod_congr _ fun _ _ => rfl
    ext i
    simp

private theorem finite_support (y : Fin k → ℝ) (s : ℝ) (f : ℝ → ℝ) (z : MassSpace)
    (hz : ∀ i : Fin k, |z i.val| = y i) (ht : ∀ i, k ≤ i → z i = 0) :
    (∑ A, draw y s A * f (∑ j ∈ A, y j)) = markKernel s f z := by
  rw [draw_prefix y s f (fun i => |z i|) hz, markKernel]
  symm
  apply Tendsto.limUnder_eq
  apply EventuallyEq.tendsto
  filter_upwards [eventually_ge_atTop k] with m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [range_add_one, inserted_zero _ _ _ notMem_range_self (by simp [ht m hm])]
    exact ih

private def label (x : Fin n → ℝ) (G : SimpleGraph (Fin n)) (i : Fin n) :=
  (Tuple.sortDesc (componentRow x G)).symm
    ((Fintype.equivFin G.ConnectedComponent) (G.connectedComponentMk i))

private theorem group_label (x : Fin n → ℝ) (G : SimpleGraph (Fin n))
    (i : Fin (Fintype.card G.ConnectedComponent)) :
    group x (label x G) i = ranked (componentRow x G) i.val := by
  rw [ranked, dite_eq_left i.isLt]
  unfold group componentRow
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  exact fun j _ => Equiv.symm_apply_eq _

private theorem reached_sum (x : Fin n → ℝ) (G : SimpleGraph (Fin n)) (M : Part n) :
    (∑ i ∈ reached G M, x i) =
      ∑ j ∈ M.image (label x G), group x (label x G) j := by
  rw [group_sum]
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [reached, mem_filter, mem_univ, true_and, mem_image, label,
    Equiv.apply_eq_iff_eq, SimpleGraph.ConnectedComponent.eq]

private theorem mass_in (x : Fin n → ℝ) (G : SimpleGraph (Fin n))
    (i : Fin (Fintype.card G.ConnectedComponent)) :
    masses x G i.val = group x (label x G) i := by
  simp only [group_label, masses, lp.coeFn_sum, Finset.sum_apply]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · exact lp.single_apply_self _ _ _
  · intro j _ hji
    exact lp.single_apply_ne _ _ _ (fun h => hji (Fin.ext h.symm))

private theorem mass_out (x : Fin n → ℝ) (G : SimpleGraph (Fin n)) (i : ℕ)
    (hi : Fintype.card G.ConnectedComponent ≤ i) : masses x G i = 0 := by
  simp only [masses, lp.coeFn_sum, Finset.sum_apply]
  apply sum_eq_zero
  intro j _
  exact lp.single_apply_ne _ _ _ (ne_of_gt (j.isLt.trans_le hi))

end Marking

open Marking

/-- Marking vertices and aggregating their components evaluates the mass kernel.
See `lem:mark-components`. -/
theorem markComponents (n : ℕ) (x : Fin n → ℝ) (s : ℝ) (G : SimpleGraph (Fin n))
    (f : ℝ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ M, draw x s M * f (∑ i ∈ reached G M, x i)) = markKernel s f (masses x G) := by
  simp_rw [reached_sum x G]
  rw [grouped]
  apply finite_support _ _ _ _ _ (mass_out x G)
  intro i
  rw [mass_in]
  exact abs_of_nonneg (sum_nonneg fun j _ => hx j)

end Entrance
