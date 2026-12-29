module

public import ExcursionPoisson.Palm

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ExcursionPoisson



/-- Deletion singles out subsets containing the deleted index. See `lem:drop`. -/
theorem firstDrop (h : Finset ℕ → ℝ) (i : ℕ) :
    dropAt (lift h) i = lift (fun u => if i ∈ u then h u else 0) := by
  ext s
  have hfilter : (s.erase i).powerset = s.powerset.filter (fun u => i ∉ u) := by
    ext u
    simp only [mem_powerset, subset_erase, mem_filter]
  unfold dropAt lift
  rw [hfilter, sum_filter, ← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by by_cases hu : i ∈ u <;> simp [hu]

/-- Weighted first differences mark the mass of a subset. See `lem:linear`. -/
theorem linearLift (s : Finset ℕ) (x : ℕ → ℝ) (h : Finset ℕ → ℝ) :
    linear s x (lift h) = lift (fun u => mass x u * h u) s := by
  unfold linear
  simp_rw [firstDrop, lift, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  have hmem : u ⊆ s := mem_powerset.mp hu
  unfold mass
  rw [sum_mul]
  symm
  refine sum_subset_zero_on_sdiff hmem ?_ ?_
  · intro i hi
    simp [(mem_sdiff.mp hi).2]
  · intro i hi
    simp [hi]

/-- Iterated differences mark the square of the mass. See `lem:quadratic`. -/
theorem quadraticLift (s : Finset ℕ) (x : ℕ → ℝ) (h : Finset ℕ → ℝ) :
    quadratic s x (lift h) = lift (fun u => (mass x u)^2 * h u) s := by
  let g (u : Finset ℕ) := mass x u * h u
  have he (i : ℕ) : linear s x (dropAt (lift h) i) = dropAt (lift g) i s := by
    rw [firstDrop, firstDrop, linearLift]
    unfold g
    simp only [lift, mul_ite, mul_zero]
  calc
    _ = linear s x (lift g) := by
      unfold quadratic linear
      refine sum_congr rfl fun i _ => ?_
      rw [← he]
      unfold linear
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [linearLift]
      unfold lift g
      exact sum_congr rfl fun u _ => by ring

/-- The score on the subset expansion equals a deletion operator. See `thm:generator`. -/
theorem generator (s : Finset ℕ) (r : ℝ) (x : ℕ → ℝ) (h : Finset ℕ → ℝ) :
    lift (fun u => rate r (mass x u) * h u) s =
      r * linear s x (lift h) + quadratic s x (lift h) / 2 := by
  rw [linearLift, quadraticLift]
  unfold lift rate
  simp_rw [div_eq_mul_inv]
  rw [mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by ring

end ExcursionPoisson
