module

public import RodIntegrals.Refinement

/-! Refined chambers with prescribed occupancies and an active-component cutoff. -/

@[expose] public section

namespace RodIntegrals

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n q : ℕ}


theorem load_comp (w : Bins n q) (ρ : Ranks n) :
    load (w ∘ ρ) = load w := by
  funext j
  unfold load
  refine card_bij' (fun i _ => ρ i) (fun i _ => ρ.symm i) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

private theorem reorder (F : Bins n q → Heights n → Ranks n → ℝ) :
    (∑ b, ∑ h, ∑ ρ, F b h ρ) = ∑ h, ∑ ρ, ∑ b, F b h ρ := by
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  exact sum_comm

theorem word_order (F : Bins n q → Heights n → Ranks n → ℝ) :
    (∑ b, ∑ h, ∑ ρ, F b h ρ) = ∑ w, ∑ h, ∑ ρ : Ranks n, F (w ∘ ρ) h ρ := by
  rw [reorder, reorder (fun w h ρ => F (w ∘ ρ) h ρ)]
  refine sum_congr rfl fun h _ => sum_congr rfl fun ρ _ => ?_
  let e : Bins n q ≃ Bins n q := ρ.symm.arrowCongr (Equiv.refl (Fin q))
  exact (Equiv.sum_comp e (fun b => F b h ρ)).symm

/-- The full joint occupancy law for any test function of the histogram. -/
theorem histogram (G : SimpleGraph (Fin n)) (o : Fin n) (F : (Fin q → ℕ) → ℝ) :
    (∑ b : Bins n q, ∑ h : Heights n, ∑ ρ : Ranks n,
      if Refined G o h b ρ then F (load b) else 0) =
      count G o * ∑ w : Bins n q, F (load w) := by
  rw [word_order (fun b h ρ => if Refined G o h b ρ then F (load b) else 0), mul_sum]
  apply sum_congr rfl
  intro w _
  rw [← word_count G o w]
  simp_rw [load_comp, sum_mul, ite_mul, one_mul, zero_mul]

/-- A weak equality component lies entirely inside a single residue class. -/
theorem residue_eq (G : SimpleGraph (Fin n)) (h : Heights n)
    (b : Bins n q) {i j : Fin n}
    (he : Relation.EqvGen (Active G q (mesh h b)) i j) : b i = b j := by
  induction he with
  | rel i j hj =>
    have hd := congrArg (fun x => x % q) hj.2
    apply Fin.ext
    simpa only [mesh, Nat.add_mod_right, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (b i).isLt, Nat.mod_eq_of_lt (b j).isLt] using hd
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem fits_small (G : SimpleGraph (Fin n)) (h : Heights n)
    (b : Bins n q) (r : ℕ) (hf : Fits b r) : Small G q (mesh h b) r := by
  intro i
  refine (card_le_card ?_).trans (hf (b i))
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, (residue_eq G h b (mem_filter.mp hj).2).symm⟩

theorem count_pos (G : SimpleGraph (Fin n)) (o : Fin n) :
    0 < count G o := by
  let h : Heights n := fun _ => ⟨n, by omega⟩
  let π : Ranks n := Equiv.refl _
  have good : Chamber G o h π := by simp [Chamber, h, Compatible]
  unfold count
  refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => by split <;> simp)
    ⟨h, mem_univ _, ?_⟩
  exact sum_pos' (fun _ _ => by split <;> simp) ⟨π, mem_univ _, by simp [good]⟩

theorem volume_pos (G : SimpleGraph (Fin n)) (o : Fin n) :
    0 < exactVolume G o :=
  div_pos (count_pos G o) (by exact_mod_cast Nat.factorial_pos n)

theorem all_words (n q : ℕ) : (∑ _ : Bins n q, (1 : ℝ)) = (q : ℝ) ^ n := by
  simp [Bins]

private theorem kept_bounds (G : SimpleGraph (Fin n)) (o : Fin n) (q r : ℕ) :
    count G o * ((q : ℝ) ^ n - ∑ w : Bins n q, if Fits w r then (0 : ℝ) else 1) ≤
      kept G o q r ∧ kept G o q r ≤ count G o * (q : ℝ) ^ n := by
  constructor
  · rw [← all_words, ← sum_sub_distrib]
    let F : (Fin q → ℕ) → ℝ := fun u => 1 - if ∀ j, u j ≤ r then 0 else 1
    change count G o * (∑ w : Bins n q, F (load w)) ≤ _
    rw [← histogram]
    refine sum_le_sum fun b _ => sum_le_sum fun h _ => sum_le_sum fun ρ _ => ?_
    change (if Refined G o h b ρ then 1 - (if Fits b r then (0 : ℝ) else 1) else 0) ≤ _
    by_cases hc : Refined G o h b ρ
    · by_cases hf : Fits b r
      · simp [hc, fits_small G h b r hf]; split <;> simp
      · simp [hc, hf]; split <;> simp
    · simp [hc]
  · rw [← all_words, ← histogram G o (fun _ : Fin q → ℕ => 1)]
    refine sum_le_sum fun b _ => sum_le_sum fun h _ => sum_le_sum fun ρ _ => ?_
    by_cases hc : Refined G o h b ρ
    · simp [hc]; split <;> simp
    · simp [hc]

/-- The relative truncation loss is at most the probability of overloading a
bin in the uniform independent allocation model. -/
theorem cutoff_bounds (G : SimpleGraph (Fin n)) (o : Fin n) (q r : ℕ) (hq : 0 < q) :
    1 - overflow n q r ≤ approxVolume G o q r / exactVolume G o ∧
      approxVolume G o q r / exactVolume G o ≤ 1 := by
  have hcount := count_pos G o
  have hq' : 0 < (q : ℝ) ^ n := by positivity
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hr : approxVolume G o q r / exactVolume G o =
      kept G o q r / (count G o * (q : ℝ) ^ n) := by
    unfold approxVolume exactVolume
    field_simp
  rw [hr, le_div_iff₀ (mul_pos hcount hq'), div_le_iff₀ (mul_pos hcount hq'), one_mul]
  refine ⟨?_, (kept_bounds G o q r).2⟩
  refine le_of_eq_of_le ?_ (kept_bounds G o q r).1
  unfold overflow
  field_simp

end

end RodIntegrals
