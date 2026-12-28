module

public import CycleExpansion.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CycleExpansion

/-- Bound the size of a family covered by short lists. See `lem:cover`. -/
theorem cover {I E : Type} (s : Finset I) (t : Finset E) (U : E → Finset I)
    (D : ℕ) (hb : ∀ e ∈ t, (U e).card ≤ D)
    (h : ∀ i ∈ s, ∃ e ∈ t, i ∈ U e) : s.card ≤ D*t.card := by
  have hsub : s ⊆ t.biUnion U := by
    intro i hi
    exact mem_biUnion.mpr (h i hi)
  calc
    s.card ≤ (t.biUnion U).card := card_le_card hsub
    _ ≤ ∑ e ∈ t, (U e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ t, D := sum_le_sum hb
    _ = D*t.card := by simp [mul_comm]

/-- Extract disjoint occurrences using bounded conflicts. See `lem:packing`. -/
theorem packing {I : Type} (s : Finset I) (B : I → Finset I)
    (D : ℕ) (hb : ∀ i ∈ s, (B i).card ≤ D)
    (hi : ∀ i, i ∈ B i) (hs : ∀ i j, i ∈ B j → j ∈ B i) :
    ∃ t ⊆ s, separated B t ∧ s.card ≤ D*t.card := by
  let family := s.powerset.filter (separated B)
  have hem : ∅ ∈ family := by simp [family, separated]
  obtain ⟨t,ht,htop⟩ := exists_max_image family Finset.card ⟨∅,hem⟩
  obtain ⟨hst,hsep⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp hst
  refine ⟨t,hsub,hsep,cover s t B D (fun i h => hb i (hsub h)) ?_⟩
  intro i him
  by_contra! h
  have hnot : i ∉ t := fun hk => h i hk (hi i)
  have ht' : insert i t ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset him hsub), ?_⟩
    intro x hx0 y hy0 hne
    rcases mem_insert.mp hx0 with rfl | hx <;>
      rcases mem_insert.mp hy0 with rfl | hy
    · exact (hne rfl).elim
    · exact fun hbad => h y hy (hs _ _ hbad)
    · exact h x hx
    · exact hsep x hx y hy hne
  have hle := htop _ ht'
  rw [card_insert_of_notMem hnot] at hle
  omega

private theorem fallingAdd (a b n : ℕ) :
    n.descFactorial (a+b) ≤ n.descFactorial a * n.descFactorial b := by
  have he := Nat.descFactorial_mul_descFactorial (n := n) (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at he
  rw [← he, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.descFactorial_le b (Nat.sub_le n a))

/-- Compare falling factorials for the disjoint cycle weights. See `lem:arrows`. -/
theorem arrows {I : Type} (s : Finset I) (l : I → ℕ) (n : ℕ) :
    n.descFactorial (∑ i ∈ s, l i) ≤ ∏ i ∈ s, n.descFactorial (l i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (fallingAdd _ _ _).trans (Nat.mul_le_mul_left _ ih)

/-- Bound the forest complement by the order. See `lem:rank`. -/
theorem rankBound (v e c a t : ℕ) (ho : e = v+a) (hc : c ≤ a+1)
    (ht : t+v = e+c) : t ≤ 2*a+1 := by
  omega

/-- Charge distinguished copies to forest complement edges. See `lem:decorations`. -/
theorem decorations {I E : Type} (s : Finset I) (t : Finset E) (U : E → Finset I)
    (D a : ℕ) (hb : ∀ e ∈ t, (U e).card ≤ D) (ht : t.card ≤ 2*a+1)
    (h : ∀ i ∈ s, ∃ e ∈ t, i ∈ U e) : s.card ≤ D*(2*a+1) := by
  exact (cover s t U D hb h).trans (Nat.mul_le_mul_left D ht)

end CycleExpansion
