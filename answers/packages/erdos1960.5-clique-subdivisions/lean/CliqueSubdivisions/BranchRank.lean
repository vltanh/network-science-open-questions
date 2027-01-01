module

public import CliqueSubdivisions.BranchBase
public import CliqueSubdivisions.PivotGraph
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace CliqueSubdivisions.Bare.Branch

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms Simplicity Pivot

variable {m n s B k : ℕ} {v : Word s m} {A : Finset (Fin n)} {S : EdgeSet n}

/-- Select the largest degree frequencies, including every tie needed to fill the list. -/
lemma sorted_roots (hm : B ≤ (heavy v 3).card) :
    ∃ ρ : Fin B ↪ Fin s, ∀ i d, i.val < (heavy v d).card → d ≤ freq v (ρ i) := by
  let σ := Tuple.sortDesc (freq v)
  have hb : B ≤ s := hm.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))
  refine ⟨(Fin.castLEEmb hb).trans σ.toEmbedding,fun i d h => ?_⟩
  have hc : (univ.filter fun j => d ≤ (freq v ∘ σ) j).card = (heavy v d).card := by
    unfold heavy
    rw [← Fintype.card_subtype,← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv σ fun _ => Iff.rfl)
  apply (Tuple.lt_card_ge_iff_apply_ge_of_antitone
    (j := i.castLE hb) (a := d) (Tuple.antitone_sortDesc (freq v))).mp
  exact lt_of_lt_of_eq h hc.symm

/-- A port is a half-edge incident with a selected root. -/
abbrev Port (d : Fin B → ℕ) := Σ i, Fin (d i)

lemma port_count {d : Fin B → ℕ} (hd : ∀ i, d i ≤ B) :
    Fintype.card (Port d) ≤ (B+1)^2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  refine (sum_le_sum (s := univ) (fun i _ => hd i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sq]
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)

lemma allocate_ports (hl : ∀ i, 2 ≤ freq v i) (hh : ∀ i, freq v i ≤ B)
    (ρ : Fin B ↪ Fin s) (hd : ∀ i, 3 ≤ freq v (ρ i)) :
    ∃ r : Port (freq v ∘ ρ) → Slot m, (∀ a, v (r a) = ρ a.1) ∧
      Branches B v r (branches v) := by
  let e (i : Fin B) := (equivFinOfCardEq
    (show (fibre v (ρ i)).card = freq v (ρ i) from rfl)).symm
  let r (a : Port (freq v ∘ ρ)) := (e a.1 a.2).val
  have hr (a : Port (freq v ∘ ρ)) : v (r a) = ρ a.1 := mem_fibre.mp (e _ _).property
  refine ⟨r,hr,fun _ hi _ he => same_branch hi (mem_fibre.mp he),
    fun _ hi => branch_degree hl hi,fun _ _ => hh _,?_,?_⟩
  · intro a
    apply high_branch
    rw [hr]
    exact hd _
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have hij : i = j := ρ.injective
    ((hr ⟨i,a⟩).symm.trans ((congrArg v he).trans (hr ⟨j,b⟩)))
  subst j
  have hab : a = b := (e i).injective (Subtype.ext he)
  rw [hab]

end

end CliqueSubdivisions.Bare.Branch
