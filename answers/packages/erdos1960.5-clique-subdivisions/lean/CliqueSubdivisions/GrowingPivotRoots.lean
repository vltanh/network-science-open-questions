module

public import CliqueSubdivisions.GrowingPivotDefs

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity Pivot

variable {m n s R D B b : ℕ} {v : Word s m} {H : SimpleGraph (Fin R)}

/-- Common degree conditions for every target at this demand. -/
structure Capacity (D B b : ℕ) (v : Word s m) : Prop where
  low : ∀ x, 2 ≤ freq v x
  high : ∀ x, freq v x ≤ D
  roots : b ≤ (heavy v D).card
  extra : 2*B ≤ (heavy v (D-1)).card

lemma Capacity.congr {v' : Word s m} (h : Capacity D B b v)
    (he : freq v' = freq v) : Capacity D B b v' := by
  refine ⟨by rw [he];exact h.low,by rw [he];exact h.high,?_,?_⟩
  · unfold heavy
    rw [he]
    exact h.roots
  unfold heavy
  rw [he]
  exact h.extra

/-- The simplicity estimate applies to the degree word alone.
With an empty target its root requirements are vacuous. -/
lemma Capacity.fit (h : Capacity D B b v) : Pivot.Fit (⊥ : SimpleGraph (Fin 0)) D v := by
  refine ⟨h.low,h.high,?_,by simp⟩
  simp [demand]

/-- Reserve the high roots and a disjoint supply for all lower degrees. -/
lemma Capacity.reserve (h : Capacity D B b v) :
    ∃ W U : Finset (Fin s), W.card = b ∧ U.card = B-b ∧ Disjoint W U ∧
      (∀ x ∈ W, D ≤ freq v x) ∧ (∀ x ∈ U, D-1 ≤ freq v x) := by
  obtain ⟨W,hW,hc⟩ := exists_subset_card_eq h.roots
  have ha : B-b ≤ (heavy v (D-1) \ W).card := by
    have h₁ := card_le_card_sdiff_add_card (s := heavy v (D-1)) (t := W)
    have h₂ := h.extra
    omega
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq ha
  exact ⟨W,U,hc,hu,disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hU hy)).2 hx,
    fun _ hx => (mem_filter.mp (hW hx)).2,
    fun _ hx => by
      have hl := (mem_filter.mp (mem_sdiff.mp (hU hx)).1).2
      exact hl⟩

lemma assign {W U : Finset (Fin s)} (hW : W.card = b) (hU : U.card = B-b)
    (hdis : Disjoint W U) (hw : ∀ x ∈ W, D ≤ freq v x) (hu : ∀ x ∈ U, D-1 ≤ freq v x)
    (hR : R ≤ B) (hd : ∀ i, deg H i ≤ D) (hb : demand H D = b) :
    ∃ ρ : Fin R ↪ Fin s, ∀ i, ρ i ∈ W ∪ U ∧ deg H i ≤ freq v (ρ i) := by
  let X := univ.filter fun i => D ≤ deg H i
  have hX : X.card = b := hb
  let f : X ≃ W := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,hX,hW])
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := ↥(Xᶜ : Finset (Fin R))) (β := U)
    (by rw [Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin,hX,hU];omega)
  let ρ (i : Fin R) :=
    if hi : i ∈ X then (f ⟨i,hi⟩).val else (g ⟨i,mem_compl.mpr hi⟩).val
  have hin : Function.Injective ρ := by
    intro i j he
    unfold ρ at he
    split_ifs at he with hi hj hj
    · exact congrArg Subtype.val (f.injective (Subtype.ext he))
    · exact (disjoint_iff_ne.mp hdis _ (f ⟨i,hi⟩).property _
        (g ⟨j,mem_compl.mpr hj⟩).property he).elim
    · exact (disjoint_iff_ne.mp hdis _ (f ⟨j,hj⟩).property _
        (g ⟨i,mem_compl.mpr hi⟩).property he.symm).elim
    exact congrArg Subtype.val (g.injective (Subtype.ext he))
  refine ⟨⟨ρ,hin⟩,fun i => ?_⟩
  change ρ i ∈ W ∪ U ∧ deg H i ≤ freq v (ρ i)
  unfold ρ
  split_ifs with hi
  · exact ⟨mem_union_left _ (f _).property,(hd _).trans (hw _ (f _).property)⟩
  have hn : ¬ D ≤ deg H i := fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)
  exact ⟨mem_union_right _ (g _).property,
    (show deg H i ≤ D-1 by omega).trans (hu _ (g _).property)⟩

/-- Every half-edge incident with a selected root participates in the search. -/
def ports (v : Word s m) (P : Finset (Fin s)) := univ.filter fun j => v j ∈ P

lemma port_count {P : Finset (Fin s)} (hP : P.card = B) (hv : ∀ x, freq v x ≤ D) :
    Fintype.card ↥(ports v P) ≤ (max D B+1)^2 := by
  rw [Fintype.card_coe,card_eq_sum_card_fiberwise (s := ports v P) (f := v) (t := P)
    (fun _ h => (mem_filter.mp h).2)]
  calc
    _ ≤ ∑ _x ∈ P, D := by
      apply sum_le_sum
      intro x _
      refine le_trans (card_le_card ?_) (hv x)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    _ = B*D := by rw [sum_const,hP,smul_eq_mul]
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)

lemma port_branches {P : Finset (Fin s)} (hf : Capacity D B b v) (hD : 4 ≤ D)
    (hP : ∀ x ∈ P, D-1 ≤ freq v x) :
    Branches (max D B) v (fun j : ↥(ports v P) => j.val) (branches v) := by
  refine ⟨fun _ hi _ he => same_branch hi (mem_fibre.mp he),
    fun _ hi => branch_degree hf.low hi,fun _ _ => (hf.high _).trans (le_max_left _ _),
    ?_,Subtype.val_injective⟩
  intro a
  exact high_branch ((show 3 ≤ D-1 by omega).trans (hP _ (mem_filter.mp a.property).2))

lemma allocate_arcs {P : Finset (Fin s)} {ρ : Fin R ↪ Fin s}
    (hρ : ∀ i, ρ i ∈ P ∧ deg H i ≤ freq v (ρ i)) :
    ∃ e : Arc H ↪ ↥(ports v P), ∀ a, v (e a).val = ρ a.val.1 := by
  have hchoice (i : Fin R) : Nonempty (↥(nbr H univ i) ↪ ↥(fibre v (ρ i))) :=
    Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_coe,Fintype.card_coe]; exact (hρ i).2)
  let g (i : Fin R) := Classical.choice (hchoice i)
  let r (a : Arc H) := (g a.val.1 ⟨a.val.2,mem_filter.mpr ⟨mem_univ _,a.property⟩⟩).val
  have hr (a : Arc H) : v (r a) = ρ a.val.1 := mem_fibre.mp (g _ _).property
  have hm (a : Arc H) : r a ∈ ports v P :=
    mem_filter.mpr ⟨mem_univ _,by rw [hr];exact (hρ _).1⟩
  have hin : Function.Injective r := by
    rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨k,l⟩,hk⟩ he
    have hik : i = k := ρ.injective
      ((hr ⟨(i,j),hi⟩).symm.trans ((congrArg v he).trans (hr ⟨(k,l),hk⟩)))
    subst k
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val ((g i).injective (Subtype.ext he))))
  exact ⟨⟨fun a => ⟨r a,hm a⟩,fun _ _ he => hin (congrArg Subtype.val he)⟩,hr⟩

/-- Restricting the family of arms preserves the disjointness certificate. -/
lemma labels_restrict {α β V : Type} {G : V → V → Prop} {r : α → V}
    (hl : Labels G r) (e : β ↪ α) : Labels G (r ∘ e) := by
  obtain ⟨L,hL,hc⟩ := hl
  refine ⟨fun v => (L v).bind (Function.partialInv e),fun a => by simp [hL],?_⟩
  intro a b hab T ht hstep
  apply hc _ _ (e.injective.ne hab) T ht
  intro x y hx he hy
  apply hstep x y hx he
  rcases hy with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (by dsimp;rw [h];exact Function.partialInv_left e.injective a)))
  exact Or.inr (Or.inr (Or.inr (by dsimp;rw [h];exact Function.partialInv_left e.injective b)))

/-- The same successful search realizes all targets in the demand class. -/
lemma routed_all {A : Finset (Fin n)} {T : EdgeSet n} {π : Shuffle m}
    {v : Word A.card m} {W U : Finset (Fin A.card)}
    (hW : W.card = b) (hU : U.card = B-b) (hdis : Disjoint W U)
    (hw : ∀ x ∈ W, D ≤ freq v x) (hu : ∀ x ∈ U, D-1 ≤ freq v x)
    (hf : Branches (max D B) v (fun j : ↥(ports v (W ∪ U)) => j.val) (branches v))
    (h : Realizes A T (v ∘ π.symm))
    (hroute : Routed v (fun j : ↥(ports v (W ∪ U)) => j.val) (compressed v π)) :
    ¬ missing D B b T := by
  rintro ⟨R,hR,H,hH,hd,hb,hno⟩
  obtain ⟨ρ,hρ⟩ := assign hW hU hdis hw hu hR hd hb
  obtain ⟨e,he⟩ := allocate_arcs hρ
  have hh (i : Slot m) :
      (host T).Adj (name A (v i)) (name A (v (mate π i))) := by
    exact (realized_adj h _ _).mpr ⟨π i,by simp,rfl⟩
  have hl := routed_labels (G := fun x y => (host T).Adj (name A x) (name A y))
    (through_seam v) (mate_mate π) hh hf.separate
    (fun a => (branch_iff v _).mp (hf.here a)) hroute
  have hl' := labels_restrict hl e
  have he' : (v ∘ (fun j : ↥(ports v (W ∪ U)) => j.val)) ∘ e =
      fun a : Arc H => ρ a.val.1 := funext he
  rw [he'] at hl'
  exact hno ⟨n,labels_model (name_inj A) hH hl'⟩

end

end CliqueSubdivisions.GrowingPivot
