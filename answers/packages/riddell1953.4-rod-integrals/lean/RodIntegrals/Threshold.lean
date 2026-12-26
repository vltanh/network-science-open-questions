module

public import RodIntegrals.Boundary

/-! Exact law and obstruction below the mean occupancy on complete graphs. -/

@[expose] public section

namespace RodIntegrals

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n q : ℕ}


private theorem fiber_count (b : Bins n q) (π : Ranks n) (j : Fin q) (r : ℕ) :
    (∑ i ∈ univ.filter (fun i => b i = j),
      if load b (b i) ≤ r ∨ ∀ v, b v = b i → π v ≤ π i then (1 : ℝ) else 0) =
      if load b j ≤ r then (load b j : ℝ) else 1 := by
  by_cases h : load b j ≤ r
  · rw [ite_eq_left h]
    calc
      _ = ∑ _ ∈ univ.filter (fun i => b i = j), (1 : ℝ) := by
        refine sum_congr rfl fun i hi => ite_eq_left (Or.inl ?_)
        rw [(mem_filter.mp hi).2]
        exact h
      _ = _ := by simp [load]
  · rw [ite_eq_right h]
    have hp : 0 < load b j := by omega
    obtain ⟨u, hu, hmax⟩ := exists_max_image _ π (card_pos.mp hp)
    have he := (mem_filter.mp hu).2
    rw [sum_eq_single_of_mem u hu]
    · exact ite_eq_left (Or.inr (fun v hv => hmax v (mem_filter.mpr
        ⟨mem_univ _, hv.trans he⟩)))
    · intro v hv hne
      have he' := (mem_filter.mp hv).2
      apply ite_eq_right
      rintro (hl | hl)
      · rw [he'] at hl
        exact h hl
      · exact hne (π.injective (le_antisymm (hmax v hv) (hl u (he.trans he'.symm))))

private theorem cut_count (o : Fin n) (b : Bins n q) (π : Ranks n)
    (ho : Ordered b π) (r : ℕ) (hr : 1 ≤ r) :
    (∑ h : Heights n, if Chamber ⊤ o h π ∧ Small ⊤ q (mesh h b) r then (1 : ℝ) else 0) =
      ∑ j, if load b j ≤ r then (load b j : ℝ) else 1 := by
  let F : Heights n → ℝ := fun h => if Small ⊤ q (mesh h b) r then 1 else 0
  calc
    _ = ∑ h, if Chamber ⊤ o h π then F h else 0 := by
      refine sum_congr rfl fun h _ => ?_
      by_cases hc : Chamber ⊤ o h π <;> simp [hc, F]
    _ = _ := by
      rw [cut_sum]
      simp only [F, small_iff_cut o π b ho _ r hr]
      rw [← sum_fiberwise _ b]
      exact sum_congr rfl fun j _ => fiber_count b π j r

private theorem complete_slice (o : Fin n) (w : Bins n q) (ρ : Ranks n)
    (r : ℕ) (hr : 1 ≤ r) :
    (∑ h : Heights n, if Refined ⊤ o h (w ∘ ρ) ρ ∧
        Small ⊤ q (mesh h (w ∘ ρ)) r then (1 : ℝ) else 0) =
      ∑ j, if load w j ≤ r then (load w j : ℝ) else 1 := by
  simp_rw [refinement_iff]
  rw [cut_count o (w ∘ ρ) _ (rank_ordered w ρ) r hr, load_comp]

/-- A bin of size m contributes m retained cuts for m ≤ r and one otherwise. -/
theorem complete_law (o : Fin n) (q r : ℕ) (hr : 1 ≤ r) :
    approxVolume ⊤ o q r =
      (∑ w : Bins n q, ∑ j, if load w j ≤ r then (load w j : ℝ) else 1) / (q : ℝ) ^ n := by
  have hk : kept ⊤ o q r = n.factorial *
      (∑ w : Bins n q, ∑ j, if load w j ≤ r then (load w j : ℝ) else 1) := by
    unfold kept
    rw [word_order (fun b h ρ =>
        if Refined ⊤ o h b ρ ∧ Small ⊤ q (mesh h b) r then (1 : ℝ) else 0), mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
    simp_rw [complete_slice o w _ r hr]
    simp [Ranks, Fintype.card_perm]
  unfold approxVolume
  rw [hk, mul_comm (q ^ n : ℝ)]
  exact mul_div_mul_left _ _ (by exact_mod_cast (Nat.factorial_pos n).ne')

/-- A cutoff below (1 − ε)n/q loses at least fraction ε on the complete graph. -/
theorem sharp_window (o : Fin n) (q r : ℕ) (hq : 0 < q) (hr : 1 ≤ r) :
    approxVolume ⊤ o q r / exactVolume ⊤ o ≤ (q : ℝ) * r / n := by
  rw [complete_volume, complete_law o q r hr]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < (q : ℝ) ^ n), mul_comm ((q : ℝ) * r)]
  calc
    _ ≤ ∑ _w : Bins n q, ∑ _j : Fin q, (r : ℝ) := by
      refine sum_le_sum fun w _ => sum_le_sum fun j _ => ?_
      split
      · exact_mod_cast ‹load w j ≤ r›
      · exact_mod_cast hr
    _ = _ := by simp [Bins]

end

end RodIntegrals
