module

public import RodIntegrals.Orders

/-! Component labels, the local order formula and its graph-uniform error. -/

@[expose] public section

namespace RodIntegrals

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n q : ℕ}


theorem label_iff (R : Fin n → Fin n → Prop) (i j : Fin n) :
    label R i = label R j ↔ Relation.EqvGen R i j := by
  have hlabel (k : Fin n) : Relation.EqvGen R k (label R k) :=
    (mem_filter.mp (min'_mem _ _)).2
  have hle (x y : Fin n) (h : Relation.EqvGen R x y) : label R x ≤ label R y :=
    min'_le _ _ (mem_filter.mpr ⟨mem_univ _, .trans _ y _ h (hlabel y)⟩)
  constructor
  · intro e
    have hi := hlabel i
    rw [e] at hi
    exact .trans _ _ _ hi (.symm _ _ (hlabel j))
  · exact fun h => le_antisymm (hle i j h) (hle j i (.symm _ _ h))

/-- The order problem at every block of a retained cell has size at most r. -/
theorem block_size (G : SimpleGraph (Fin n)) (q : ℕ) (a : Fin n → ℕ)
    (r : ℕ) (hs : Small G q a r) (j : Fin n) :
    Fintype.card (Block (label (Active G q a)) j) ≤ r := by
  rw [Fintype.card_subtype]
  by_cases hx : ∃ i, label (Active G q a) i = j
  · obtain ⟨i, hi⟩ := hx
    refine (card_le_card ?_).trans (hs i)
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, (label_iff _ _ _).mp (hi.trans (mem_filter.mp hk).2.symm)⟩
  · push Not at hx
    simp [hx]

private theorem refine_edges (G : SimpleGraph (Fin n)) (o : Fin n)
    (h : Heights n) (b : Bins n q) (ρ : Ranks n) (r : ℕ) :
    Refined G o h b ρ ∧ Small G q (mesh h b) r ↔
      ((h o).val = n ∧ (∀ i j, G.Adj i j → mesh h b i ≤ mesh h b j + q) ∧
      Small G q (mesh h b) r) ∧
      (∀ i j, Active G q (mesh h b) i j → ρ i < ρ j) := by
  constructor
  · rintro ⟨⟨ho, he⟩, hs⟩
    exact ⟨⟨ho, fun i j hij => (he i j hij).1, hs⟩, fun i j hij => (he i j hij.1).2 hij.2⟩
  · rintro ⟨⟨ho, he, hs⟩, ha⟩
    exact ⟨⟨ho, fun i j hij => ⟨he i j hij, fun hq => ha i j ⟨hij, hq⟩⟩⟩, hs⟩

theorem cell_count (G : SimpleGraph (Fin n)) (o : Fin n) (h : Heights n)
    (b : Bins n q) (r : ℕ) :
    (∑ ρ : Ranks n, if Refined G o h b ρ ∧ Small G q (mesh h b) r then (1 : ℝ) else 0) =
      n.factorial * cell G o h b r := by
  unfold cell
  by_cases hc : (h o).val = n ∧ (∀ i j, G.Adj i j → mesh h b i ≤ mesh h b j + q) ∧
      Small G q (mesh h b) r
  · rw [ite_eq_left hc, ← extension_product _ _ (fun i j h => (label_iff _ _ _).mpr (.rel i j h))]
    refine sum_congr rfl fun ρ _ => ?_
    exact if_congr ((refine_edges G o h b ρ r).trans (and_iff_right hc)) rfl rfl
  · rw [ite_eq_right hc, mul_zero]
    refine sum_eq_zero fun ρ _ => ite_eq_right ?_
    exact fun he => hc ((refine_edges _ _ _ _ _ _).mp he).1

/-- The local formula equals the globally ranked chamber sum. -/
theorem local_formula (G : SimpleGraph (Fin n)) (o : Fin n) (q r : ℕ) :
    localVolume G o q r = approxVolume G o q r := by
  unfold localVolume approxVolume kept
  simp_rw [cell_count, ← mul_sum]
  rw [mul_comm (q ^ n : ℝ)]
  exact (mul_div_mul_left _ _ (by exact_mod_cast (Nat.factorial_pos n).ne')).symm

/-- Finite relative guarantee for the local formula with the pinned normalization. -/
theorem local_window {G : SimpleGraph (Fin n)} (hG : G.Connected) (o : Fin n) (q : ℕ)
    (hq : 0 < q) (hs : 18 * (q : ℝ) * Real.log q ≤ n) :
    1 - ((q : ℝ)⁻¹) ^ 2 ≤ localVolume G o q (window n q) / pinnedVolume G o ∧
      localVolume G o q (window n q) / pinnedVolume G o ≤ 1 := by
  rw [local_formula, ← normalization hG]
  exact window_bound G o q hq hs

open Filter Topology

/-- A relative equivalent for all connected graph sequences. -/
theorem local_limit {N Q : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (N i)))
    (hG : ∀ i, (G i).Connected) (o : ∀ i, Fin (N i)) (hq : Tendsto Q atTop atTop)
    (hs : Tendsto (fun i => (Q i : ℝ) * Real.log (Q i) / N i) atTop (𝓝 0)) :
    Tendsto (fun i => localVolume (G i) (o i) (Q i) (window (N i) (Q i)) /
      pinnedVolume (G i) (o i)) atTop (𝓝 1) := by
  have he (i : ℕ) := normalization (hG i) (o i)
  simp_rw [local_formula, ← he]
  exact graphwise_limit G o hq hs

end

end RodIntegrals
