module

public import CliqueSubdivisions.PivotDeletion

/-! Choose roots of sufficient degree and allocate an arm to every oriented
edge of the target, without a degree ordering of its vertices. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity

variable {m s R D : ℕ} {v : Word s m} {H : SimpleGraph (Fin R)}

abbrev Arc (H : SimpleGraph (Fin R)) := {a : Fin R × Fin R // H.Adj a.1 a.2}

def arc {i j : Fin R} (h : H.Adj i j) : Arc H := ⟨(i,j),h⟩

lemma arc_count (H : SimpleGraph (Fin R)) (D : ℕ) :
    Fintype.card (Arc H) ≤ (max D R+1)^2 := by
  refine (Fintype.card_subtype_le (fun a : Fin R × Fin R => H.Adj a.1 a.2)).trans ?_
  rw [Fintype.card_prod,Fintype.card_fin,← sq]
  exact Nat.pow_le_pow_left (by omega) _

def heavy (v : Word s m) (d : ℕ) := univ.filter fun j => d ≤ freq v j

structure Fit (H : SimpleGraph (Fin R)) (D : ℕ) (v : Word s m) : Prop where
  low : ∀ x, 2 ≤ freq v x
  high : ∀ x, freq v x ≤ D
  roots : demand H D ≤ (heavy v D).card
  extra : 2*R ≤ (heavy v (D-1)).card

lemma fit_eq {v' : Word s m} (h : Fit H D v) (he : freq v' = freq v) : Fit H D v' := by
  refine ⟨by rw [he];exact h.low,by rw [he];exact h.high,?_,?_⟩
  · unfold heavy
    rw [he]
    exact h.roots
  unfold heavy
  rw [he]
  exact h.extra

lemma high_set (h : Fit H D v) :
    ∃ W : Finset (Fin s), W.card = demand H D ∧ ∀ x ∈ W, D ≤ freq v x := by
  obtain ⟨W,hW,hc⟩ := exists_subset_card_eq h.roots
  exact ⟨W,hc,fun _ hx => (mem_filter.mp (hW hx)).2⟩

lemma root_choice (h : Fit H D v) (hd : ∀ i, deg H i ≤ D) :
    ∃ ρ : Fin R ↪ Fin s, ∀ i, D-1 ≤ freq v (ρ i) ∧ deg H i ≤ freq v (ρ i) := by
  let B := univ.filter fun i => D ≤ deg H i
  obtain ⟨W,hc,hW⟩ := high_set h
  let A := heavy v (D-1) \ W
  have hb : W.card ≤ R := hc.le.trans (by
    exact (card_le_univ B).trans_eq (Fintype.card_fin R))
  have ha : R ≤ A.card := by
    have h₁ := card_le_card_sdiff_add_card (s := heavy v (D-1)) (t := W)
    have h₂ := h.extra
    unfold A
    omega
  let f : B ≃ W := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,hc];rfl)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin R) (β := A)
    (by rw [Fintype.card_fin,Fintype.card_coe]; exact ha)
  let ρ (i : Fin R) := if hi : i ∈ B then (f ⟨i,hi⟩).val else (g i).val
  have hin : Function.Injective ρ := by
    intro i j he
    unfold ρ at he
    split_ifs at he with hi hj hj
    · exact congrArg Subtype.val (f.injective (Subtype.ext he))
    · exact ((mem_sdiff.mp (g j).property).2 (he ▸ (f ⟨i,hi⟩).property)).elim
    · exact ((mem_sdiff.mp (g i).property).2 (he.symm ▸ (f ⟨j,hj⟩).property)).elim
    exact g.injective (Subtype.ext he)
  refine ⟨⟨ρ,hin⟩,fun i => ?_⟩
  change D-1 ≤ freq v (ρ i) ∧ deg H i ≤ freq v (ρ i)
  by_cases hi : i ∈ B
  · rw [show ρ i = (f ⟨i,hi⟩).val from dite_eq_left hi]
    exact ⟨(Nat.sub_le D _).trans (hW _ (f _).property), (hd _).trans (hW _ (f _).property)⟩
  rw [show ρ i = (g i).val from dite_eq_right hi]
  have hl := (mem_filter.mp (mem_sdiff.mp (g i).property).1).2
  have hn : ¬ D ≤ deg H i := fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)
  exact ⟨hl,(show deg H i ≤ D-1 by omega).trans hl⟩

lemma root_arms (hD : 4 ≤ D) (hd : ∀ i, deg H i ≤ D) (h : Fit H D v) :
    ∃ (ρ : Fin R ↪ Fin s) (r : Arc H → Slot m), (∀ a, v (r a) = ρ a.val.1) ∧
      Branches (max D R) v r (branches v) := by
  obtain ⟨ρ,hρ⟩ := root_choice h hd
  have hchoice (i : Fin R) : Nonempty (↥(nbr H univ i) ↪ ↥(fibre v (ρ i))) :=
    Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_coe,Fintype.card_coe]; exact (hρ i).2)
  let g (i : Fin R) := Classical.choice (hchoice i)
  let r (a : Arc H) := (g a.val.1 ⟨a.val.2,mem_filter.mpr ⟨mem_univ _,a.property⟩⟩).val
  have hr (a : Arc H) : v (r a) = ρ a.val.1 := mem_fibre.mp (g _ _).property
  refine ⟨ρ,r,hr,fun _ hi _ he => same_branch hi (mem_fibre.mp he),
    fun _ hi => branch_degree h.low hi,fun _ _ => (h.high _).trans (le_max_left _ _),?_,?_⟩
  · intro a
    refine high_branch ?_
    rw [hr]
    exact (show 3 ≤ D-1 by omega).trans (hρ _).1
  rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨k,l⟩,hk⟩ he
  have hik : i = k := ρ.injective
    ((hr ⟨(i,j),hi⟩).symm.trans ((congrArg v he).trans (hr ⟨(k,l),hk⟩)))
  subst k
  exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val ((g i).injective (Subtype.ext he))))

end

end CliqueSubdivisions.Pivot
