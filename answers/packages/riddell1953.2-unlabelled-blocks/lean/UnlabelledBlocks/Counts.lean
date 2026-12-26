module

public import UnlabelledBlocks.Cuts

/-! Exact coefficient formula for unlabelled graphs by vertex connectivity. -/

@[expose] public section

namespace UnlabelledBlocks

open Finset
open scoped BigOperators Classical Pointwise

noncomputable section

theorem polynomial_coefficient {G A : Type} [Group G] [Fintype G] [DecidableEq A]
    [MulAction G A] (g : G) (E : Finset A) (F : Finset (Finset A)) (m : ℕ) :
    (orbitProduct g E F).coeff m = #(selections g E F m) := by
  unfold orbitProduct selections
  rw [prod_one_add, Polynomial.finsetSum_coeff]
  simp only [prod_pow_eq_pow_sum, Polynomial.coeff_X_pow, eq_comm (a := m), sum_boole]

variable {n r m : ℕ}

theorem relabel_hits (g : Equiv.Perm (Fin n)) (X : Graph n)
    (h : Hits (cuts n r) X) : Hits (cuts n r) (g • X) := by
  refine hits_iff.mpr ?_
  intro U V hU hV hd hs
  have hd' : Disjoint (g⁻¹ • U) (g⁻¹ • V) := by
    rw [disjoint_iff_inter_eq_empty, ← smul_finset_inter,
      disjoint_iff_inter_eq_empty.mp hd, smul_finset_empty]
  obtain ⟨i, hi, j, hj, he⟩ := hits_iff.mp h _ _
    (smul_finset_nonempty.mpr hU) (smul_finset_nonempty.mpr hV)
    hd' (by rw [card_smul_finset, card_smul_finset]; exact hs)
  refine ⟨g • i, mem_inv_smul_finset_iff.mp hi, g • j, mem_inv_smul_finset_iff.mp hj, ?_⟩
  have hem : g • ({i, j} : Finset (Fin n)) ∈ g • X := smul_mem_smul_finset he
  rw [smul_finset_insert, smul_finset_singleton] at hem
  exact hem

theorem relabel_pairs (g : Equiv.Perm (Fin n)) : g • pairs n = pairs n := by
  refine eq_of_subset_of_card_le ?_ (by rw [card_smul_finset])
  intro e he
  obtain ⟨d, hd, rfl⟩ := mem_smul_finset.mp he
  exact mem_powersetCard.mpr ⟨subset_univ _, (card_smul_finset _ _).trans
    (mem_powersetCard.mp hd).2⟩

/-- The exact cut sieve for unlabelled r-connected graphs, after clearing
the factorial denominator. Taking r = 2 counts stars of order at least three. -/
theorem count_by_orbit_products (hr : r < n) (m : ℕ) :
    (connectedCount n m r : ℤ) * n.factorial =
      ∑ g : Equiv.Perm (Fin n), ∑ F ∈ (cuts n r).powerset,
        (-1 : ℤ) ^ #F * (orbitProduct g (pairs n) F).coeff m := by
  have h := orbit_sieve (Equiv.Perm (Fin n)) (pairs n) relabel_pairs
    (cuts n r) relabel_hits m
  have eq : (fun X : Graph n => Survives X r) = Hits (cuts n r) :=
    funext fun X => propext (survives_iff hr X)
  simp only [Fintype.card_perm, Fintype.card_fin] at h
  simp only [connectedCount, eq, polynomial_coefficient]
  exact h

end

end UnlabelledBlocks
