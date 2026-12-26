module

public import RodIntegrals.Threshold

/-! A uniform order induces independent uniform orders within the blocks of any partition. -/

@[expose] public section

namespace RodIntegrals

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n q : ℕ}


variable (R : Fin n → Fin n → Prop) (c : Fin n → Fin n)

private abbrev Actions (c : Fin n → Fin n) := ∀ j, Equiv.Perm (Block c j)

private def blockPerm (σ : Actions c) : Ranks n :=
  (Equiv.sigmaFiberEquiv c).symm.trans
    ((Equiv.sigmaCongrRight σ).trans (Equiv.sigmaFiberEquiv c))

private theorem blockPerm_apply (σ : Actions c) (j : Fin n) (i : Block c j) :
    blockPerm c σ i = (σ j i).val := by
  rcases i with ⟨i, rfl⟩
  rfl

private theorem induced (j : Fin n) (π : Ranks n) :
    ∃ τ : Equiv.Perm (Block c j), ∀ i k, π i.val < π k.val ↔ (τ i).val < (τ k).val := by
  let f : Block c j → Fin n := fun i => π i
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (π.injective he)
  let e := Equiv.ofInjective f hf
  let o := Fintype.orderIsoFinOfCardEq (Block c j) rfl
  let o' := Fintype.orderIsoFinOfCardEq (Set.range f) (Fintype.card_congr e.symm)
  refine ⟨e.trans (o'.symm.trans o).toEquiv, ?_⟩
  intro i k
  change e i < e k ↔ (o'.symm.trans o) (e i) < (o'.symm.trans o) (e k)
  rw [OrderIso.lt_iff_lt]

private def extendsBlock (j : Fin n) (π : Ranks n) (σ : Equiv.Perm (Block c j)) : Prop :=
  ∀ i k, R i.val k.val → π (σ i).val < π (σ k).val

private theorem block_count (j : Fin n) (π : Ranks n) :
    (∑ σ : Equiv.Perm (Block c j), if extendsBlock R c j π σ then (1 : ℝ) else 0) =
      (∑ σ : Equiv.Perm (Block c j),
        if ∀ i k : Block c j, R i k → (σ i).val < (σ k).val then (1 : ℝ) else 0) := by
  obtain ⟨τ, ht⟩ := induced c j π
  let e : Equiv.Perm (Block c j) ≃ Equiv.Perm (Block c j) :=
    ⟨fun σ => σ.trans τ, fun σ => σ.trans τ.symm,
      by intro σ; ext i; simp, by intro σ; ext i; simp⟩
  rw [← Equiv.sum_comp e (fun σ : Equiv.Perm (Block c j) =>
    if ∀ i k : Block c j, R i k → (σ i).val < (σ k).val then (1 : ℝ) else 0)]
  refine sum_congr rfl fun σ _ => ?_
  have he : extendsBlock R c j π σ ↔
      ∀ i k : Block c j, R i k → (e σ i).val < (e σ k).val := by
    unfold extendsBlock
    simp only [ht]
    rfl
  simp only [he]

private abbrev extendsAll (π : Ranks n) : Prop := ∀ i k, R i k → π i < π k

private theorem action_iff (hc : ∀ i k, R i k → c i = c k) (π : Ranks n) (σ : Actions c) :
    extendsAll R ((blockPerm c σ).trans π) ↔ ∀ j, extendsBlock R c j π (σ j) := by
  constructor
  · intro hh j i k h
    have he := hh _ _ h
    rw [Equiv.trans_apply, Equiv.trans_apply, blockPerm_apply, blockPerm_apply] at he
    exact he
  · intro hh i k h
    let x : Block c (c i) := ⟨i, rfl⟩
    let y : Block c (c i) := ⟨k, (hc i k h).symm⟩
    change π (blockPerm c σ x) < π (blockPerm c σ y)
    rw [blockPerm_apply, blockPerm_apply]
    exact hh _ x y h

private theorem average_action (hc : ∀ i k, R i k → c i = c k) (π : Ranks n) :
    (∑ σ : Actions c, if extendsAll R ((blockPerm c σ).trans π) then (1 : ℝ) else 0) =
      ∏ j, ∑ σ : Equiv.Perm (Block c j), if ∀ i k : Block c j,
        R i k → (σ i).val < (σ k).val then (1 : ℝ) else 0 := by
  calc
    _ = ∏ j, ∑ σ : Equiv.Perm (Block c j),
        if extendsBlock R c j π σ then (1 : ℝ) else 0 := by
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun σ _ => ?_
      rw [prod_boole]
      simp only [mem_univ, forall_true_left, action_iff R c hc]
    _ = _ := prod_congr rfl fun j _ => block_count R c j π

private theorem reindex (σ : Actions c) :
    (∑ π : Ranks n, if extendsAll R ((blockPerm c σ).trans π) then (1 : ℝ) else 0) =
      ∑ π : Ranks n, if extendsAll R π then (1 : ℝ) else 0 := by
  let τ := blockPerm c σ
  let e : Ranks n ≃ Ranks n :=
    ⟨fun π => τ.trans π, fun π => τ.symm.trans π,
      by intro π; ext i; simp, by intro π; ext i; simp⟩
  exact Equiv.sum_comp e (fun π => if extendsAll R π then (1 : ℝ) else 0)

/-- Extension probabilities multiply for blocks containing all the constraints. -/
theorem extension_product (hc : ∀ i k, R i k → c i = c k) :
    (∑ π : Ranks n, if ∀ i k, R i k → π i < π k then (1 : ℝ) else 0) =
      n.factorial * ∏ j, extensionFraction R c j := by
  have hs : (∑ σ : Actions c, ∑ π : Ranks n,
      if extendsAll R ((blockPerm c σ).trans π) then (1 : ℝ) else 0) =
      ∑ π : Ranks n, ∑ σ : Actions c,
      if extendsAll R ((blockPerm c σ).trans π) then (1 : ℝ) else 0 := sum_comm
  simp_rw [reindex R c, average_action R c hc] at hs
  simp only [sum_const, card_univ, nsmul_eq_mul, Ranks, Fintype.card_perm,
    Fintype.card_fin, Actions, Fintype.card_pi, Nat.cast_prod, extendsAll] at hs
  unfold extensionFraction
  rw [prod_div_distrib, ← mul_div_assoc, eq_div_iff (by
    exact ne_of_gt (prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos (Fintype.card (Block c j))))]
  rw [mul_comm]
  exact hs

end

end RodIntegrals
