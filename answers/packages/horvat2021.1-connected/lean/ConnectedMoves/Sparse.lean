module

public import ConnectedMoves.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ConnectedMoves

/-- Dividing contracted tree degrees between prescribed sides, `lem:allocate`. -/
theorem allocate {V : Type} [Fintype V] (b : V → ℤ) (P Q : Finset V)
    (hp : P.card ≤ 2) (hq : Q.card ≤ 2) (hd : Disjoint P Q)
    (hb : ∀ x, b x ≤ 1) (ht : ∑ x, b x = 4) :
    ∃ S : Finset V, P ⊆ S ∧ Disjoint S Q ∧
      ∑ x ∈ S, b x = 2 ∧ ∑ x ∈ Sᶜ, b x = 2 := by
  classical
  have bound (S : Finset V) (h : S.card ≤ 2) : ∑ x ∈ S, b x ≤ 2 := by
    have hh := sum_le_sum (s := S) (fun x _ => hb x)
    simp only [sum_const, nsmul_eq_mul, mul_one] at hh
    omega
  let D := (univ : Finset V).powerset.filter
    (fun S => P ⊆ S ∧ Disjoint S Q ∧ ∑ x ∈ S, b x ≤ 2)
  have hpD : P ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), Subset.rfl, hd, bound P hp⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image D card ⟨P,hpD⟩
  obtain ⟨_,hP,hQ,hle⟩ := mem_filter.mp hS
  have hs : ∑ x ∈ S, b x = 2 := by
    by_contra hn
    have heq : S = Qᶜ := by
      apply Subset.antisymm
      · intro x hx
        exact mem_compl.mpr (disjoint_left.mp hQ hx)
      intro x hx
      by_contra h
      have hm : insert x S ∈ D := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_, ?_, ?_⟩
        · exact hP.trans (subset_insert _ _)
        · exact disjoint_insert_left.mpr ⟨mem_compl.mp hx,hQ⟩
        · rw [sum_insert h]; have := hb x; omega
      have hh := hmax _ hm
      rw [card_insert_of_notMem h] at hh
      omega
    rw [heq] at hle hn
    have := sum_add_sum_compl Q b
    have := bound Q hq
    omega
  refine ⟨S,hP,hQ,hs,?_⟩
  have := sum_add_sum_compl S b
  omega

/-- Support of trails with at most two exceptional candidates per row, `lem:support`. -/
theorem support {V : Type} (E : V → V → Prop) (U R : Finset V) (r : ℕ)
    (hR : R.card ≤ 8*r)
    (hd : ∑ x ∈ U, (row E U x).card ≤ 2*U.card + 2*r)
    (hs : ∀ x ∈ U, x ∉ R →
      ∃ (S : Finset V) (z : V), S ⊆ U ∧ 5 ≤ S.card ∧
        ∀ y ∈ S, x ≠ y → z ≠ y → E x y) :
    U.card ≤ 26*r := by
  classical
  have h (x : V) (hx : x ∈ U \ R) : 3 ≤ (row E U x).card := by
    obtain ⟨S,z,hSU,hS,hN⟩ := hs x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    have hT : S ⊆ insert x (insert z (row E U x)) := by
      intro y hy
      by_cases he : x = y
      · exact he ▸ mem_insert_self _ _
      by_cases hz : z = y
      · subst y; exact mem_insert_of_mem (mem_insert_self _ _)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hSU hy,hN y hy he hz⟩))
    have := card_le_card hT
    have := card_insert_le x (insert z (row E U x))
    have := card_insert_le z (row E U x)
    omega
  have hl := sum_le_sum h
  simp only [sum_const, smul_eq_mul] at hl
  have hu := sum_le_sum_of_subset_of_nonneg (f := fun x => (row E U x).card)
    (sdiff_subset (s := U) (t := R)) (fun _ _ _ => Nat.zero_le _)
  have hc := card_le_card_sdiff_add_card (s := U) (t := R)
  omega

end ConnectedMoves
