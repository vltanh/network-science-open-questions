module

public import CliqueSubdivisions.Necessity

/-! Assignment of incident edges to arms and the exact-step reduction. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n k L : ℕ}

variable {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin k)}

private def port {i j} (h : H.Adj i j) : Fin (deg H i) :=
  ((nbr H univ i).orderIsoOfFin (show _ = deg H i by rfl)).symm
    ⟨j,(nbr_mem _ _ _ _).mpr ⟨mem_univ _,h⟩⟩

private theorem port_unique {i j u v} (h : H.Adj i j) (hu : H.Adj u v)
    (he : some (i,(port h).val) = some (u,(port hu).val)) : i = u ∧ j = v := by
  obtain ⟨rfl,he'⟩ := Prod.mk.inj (Option.some.inj he)
  refine ⟨rfl, ?_⟩
  have hport : port h = port hu := Fin.ext he'
  exact congrArg Subtype.val
    (((nbr H univ i).orderIsoOfFin (show _ = deg H i by rfl)).symm.injective hport)

theorem rank_demand (ha : Antitone (deg H)) (i : Fin k) :
    i.val < demand H (deg H i) := by
  rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, ← Fin.card_Iic]
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, ha (mem_Iic.mp hj)⟩

theorem routed (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ)
    (ha : Antitone (deg H)) (R : Router G k L)
    (hd : ∀ d, demand H d ≤ supply G d) : Contains H G L := by
  have enough (i : Fin k) : deg H i ≤ R.cap i :=
    R.enough i _ ((rank_demand ha i).trans_le (hd _))
  have paths (i j) (h : H.Adj i j) :
      ∃ p : Route G (R.root i) (R.root j) L, ∀ x, Interior p x →
        R.label x = some (i,(port h).val) ∨ R.label x = some (j,(port h.symm).val) :=
    R.link i j h.ne _ _ ((port h).isLt.trans_le (enough i))
      ((port h.symm).isLt.trans_le (enough j))
  choose path trace using paths
  refine ⟨⟨R.root,path,?_,?_⟩⟩
  · intro i j h x hx u he
    have hh := trace i j h x hx
    simp [he,R.free] at hh
  · intro i j u w h h' v hx hx'
    rcases trace _ _ h v hx with hv|hv <;> rcases trace _ _ h' v hx' with ht|ht
    · exact Or.inl (port_unique h h' (hv.symm.trans ht))
    · exact Or.inr (port_unique h h'.symm (hv.symm.trans ht))
    · exact Or.inr (port_unique h.symm h' (hv.symm.trans ht)).symm
    · exact Or.inl (port_unique h.symm h'.symm (hv.symm.trans ht)).symm

/-- Simultaneous degree test for a target listed in decreasing degree order. -/
theorem degree_test (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (ha : Antitone (deg H)) (R : Router G k L) :
    Contains H G L ↔ ∀ d, demand H d ≤ supply G d :=
  ⟨necessary H G L hH, routed H G L ha R⟩

theorem clique_degree (k : ℕ) (i : Fin k) :
    deg (⊤ : SimpleGraph (Fin k)) i = k-1 := by
  have h : nbr (⊤ : SimpleGraph (Fin k)) univ i = univ.erase i := by
    ext j
    simp [nbr_mem,SimpleGraph.top_adj,ne_comm]
  rw [deg,h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem clique_demand (k d : ℕ) :
    demand (⊤ : SimpleGraph (Fin k)) d = if d ≤ k-1 then k else 0 := by
  unfold demand
  by_cases h : d ≤ k-1 <;> simp [clique_degree,h]

theorem supply_antitone (G : SimpleGraph (Fin n)) : Antitone (supply G) := by
  intro i j hij
  apply card_le_card
  intro v hv
  obtain ⟨hm,hv⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hm,hij.trans hv⟩

theorem clique_necessary (hk : 3 ≤ k) (hp : Contains (⊤ : SimpleGraph (Fin k)) G L) :
    k ≤ supply G (k-1) := by
  have ht := necessary _ _ _ (fun i => by rw [clique_degree]; omega) hp (k-1)
  simpa [clique_demand] using ht

/-- The test for a complete graph reduces to a single degree. -/
theorem clique_test (G : SimpleGraph (Fin n)) (k L : ℕ) (hk : 3 ≤ k) (R : Router G k L) :
    Contains (⊤ : SimpleGraph (Fin k)) G L ↔ k ≤ supply G (k-1) := by
  refine ⟨clique_necessary hk,fun ht => ?_⟩
  apply routed _ _ _ _ R
  · intro d
    rw [clique_demand]
    split
    · rename_i hd
      exact ht.trans (supply_antitone G hd)
    · exact Nat.zero_le _
  · intro i j _
    simp [clique_degree]

/-- If lesser degree demands are met when the highest one is first met,
a router there certifies the true hitting time for this target. -/
theorem first_target (G : ℕ → SimpleGraph (Fin n)) (H : SimpleGraph (Fin k)) (L m D : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (ha : Antitone (deg H))
    (R : Router (G m) k L) (hd : ∀ i, deg H i ≤ D)
    (hl : ∀ d < D, demand H d ≤ supply (G m) d)
    (hf : First (fun i => demand H D ≤ supply (G i) D) m) :
    First (fun i => ∃ l, Contains H (G i) l) m := by
  refine ⟨⟨L,routed H _ _ ha R ?_⟩,?_⟩
  · intro d
    rcases lt_trichotomy d D with h|rfl|h
    · exact hl d h
    · exact hf.1
    · have hz : demand H d = 0 := by
        unfold demand
        simp [show ∀ i, ¬d ≤ deg H i from fun i => (hd i).trans_lt h |>.not_ge]
      rw [hz]
      exact Nat.zero_le _
  · rintro i hi ⟨l,hp⟩
    exact hf.2 i hi (necessary _ _ _ hH hp D)

/-- A certificate is only needed at the first sufficient degree count. -/
theorem first_clique (G : ℕ → SimpleGraph (Fin n)) (k L m : ℕ) (hk : 3 ≤ k)
    (R : Router (G m) k L) (hf : First (fun i => k ≤ supply (G i) (k-1)) m) :
    First (fun i => ∃ l, Contains (⊤ : SimpleGraph (Fin k)) (G i) l) m := by
  refine ⟨⟨L,(clique_test _ _ _ hk R).mpr hf.1⟩,?_⟩
  rintro i hi ⟨l,hp⟩
  exact hf.2 i hi (clique_necessary hk hp)

end

end CliqueSubdivisions
