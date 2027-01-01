module

public import CliqueSubdivisions.ContactPaths

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

variable {n : ℕ}

open Contact

theorem contact_old (S : EdgeSet n) (A : Finset (Fin n)) (D : ℕ) (hD : 4 ≤ D)
    (ha : ∀ v ∈ A, v ∉ badContact S)
    (hd : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → w ∉ cluster S v) (x : Fin n) :
    x.castSucc ∈ qualified (host (attachVertex S A)) D ↔ x ∈ qualified (host S) D := by
  exact ⟨qualified_old hD ha hd,attach_qualified S A D x⟩

private lemma set_size {m : ℕ} (U : Finset (Fin m)) :
    U.card = ∑ x : Fin m, if x ∈ U then 1 else 0 := by
  rw [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]

theorem contact_supply (S : EdgeSet n) (A : Finset (Fin n)) (D : ℕ) (hD : 4 ≤ D)
    (ha : ∀ v ∈ A, v ∉ badContact S)
    (hd : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → w ∉ cluster S v) :
    (Fin.last n ∈ qualified (host (attachVertex S A)) D ↔ D ≤ (A ∩ cyc S).card) ∧
    supply (host (attachVertex S A)) D =
      supply (host S) D + if D ≤ (A ∩ cyc S).card then 1 else 0 := by
  have h : Fin.last n ∈ qualified (host (attachVertex S A)) D ↔ D ≤ (A ∩ cyc S).card := by
    refine ⟨fun hx => (mem_filter.mp hx).2.trans (last_upper hd),fun he => ?_⟩
    exact last_lower ((show 2 ≤ D by omega).trans he) he
  refine ⟨h,?_⟩
  change (qualified (host (attachVertex S A)) D).card =
    (qualified (host S) D).card + if D ≤ (A ∩ cyc S).card then 1 else 0
  rw [set_size,set_size (qualified (host S) D),Fin.sum_univ_castSucc]
  simp only [contact_old S A D hD ha hd,h]

end

end CliqueSubdivisions
