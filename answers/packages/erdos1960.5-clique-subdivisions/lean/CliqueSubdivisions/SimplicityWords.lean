module

public import CliqueSubdivisions.SimplicityCost

@[expose] public section

namespace CliqueSubdivisions.Simplicity

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {s m u : ℕ}

def oriented (w : Word s m) (i : Slot m) := (w i, w (turn i))

def Simple (w : Word s m) :=
  (∀ i, w i ≠ w (turn i)) ∧ Function.Injective (oriented w)

private lemma good_iff (w : Word s m) (π : Shuffle m) :
    Good (pairs w) π ↔ Simple (w ∘ π.symm) := by
  constructor
  · intro h
    have hn (a : Slot m) : w a ≠ w (mate π a) := by
      intro he
      exact h.1 (a,mate π a) ((mem_pairs _ _).mpr ⟨(mate_ne _ _).symm, he⟩) rfl
    constructor
    · intro i
      simpa [Function.comp_def,mate] using hn (π.symm i)
    intro i j he
    by_contra hne
    let a := π.symm i
    let b := π.symm j
    have hab : a ≠ b := fun h => hne (π.symm.injective h)
    have he₁ : w a = w b := congrArg Prod.fst he
    have he₂ : w (mate π a) = w (mate π b) := by
      simpa [a,b,mate,oriented] using congrArg Prod.snd he
    have h₁ : a ≠ mate π b := fun h => hn b (he₁.symm.trans (congrArg w h))
    have h₂ : b ≠ mate π a := fun h => hn a (he₁.trans (congrArg w h))
    exact h.2 (a,b) ((mem_pairs _ _).mpr ⟨hab,he₁⟩) (mate π a,mate π b)
      ((mem_pairs _ _).mpr ⟨(mate_inj π).ne hab,he₂⟩) ⟨h₁,h₂,rfl,rfl⟩
  intro h
  constructor
  · intro p hp he
    have hn := h.1 (π p.1)
    apply hn
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, ← he, mate] using
      ((mem_pairs _ _).mp hp).2
  intro p hp q hq hd
  have hab := ((mem_pairs _ _).mp hp).1
  apply hab
  apply π.injective
  apply h.2
  apply Prod.ext
  · simp [oriented, ((mem_pairs _ _).mp hp).2]
  have hq' := ((mem_pairs _ _).mp hq).2
  rw [← hd.2.2.1, ← hd.2.2.2] at hq'
  exact hq'

private abbrev Fibre (w : Word s m) (j : Fin s) := {a : Slot m // w a = j}

private def sections (v w : Word s m) (π : {π : Shuffle m // v ∘ π = w})
    (j : Fin s) : Fibre w j ≃ Fibre v j :=
  Equiv.subtypeEquiv π.val fun a => by rw [← congrFun π.property a]; rfl

private lemma sections_bijective (v w : Word s m) : Function.Bijective (sections v w) := by
  constructor
  · intro π σ h
    apply Subtype.ext
    apply Equiv.ext
    intro a
    exact congrArg Subtype.val
      (congrArg (fun f : Fibre w (w a) ≃ Fibre v (w a) => f ⟨a,rfl⟩) (congrFun h (w a)))
  intro e
  let g (a : Slot m) := (e (w a) ⟨a,rfl⟩).val
  have hg (a : Slot m) (j : Fin s) (h : w a = j) : g a = (e j ⟨a,h⟩).val := by subst j; rfl
  have hf (a : Slot m) : v (g a) = w a := (e (w a) ⟨a,rfl⟩).property
  have hi : Function.Injective g := by
    intro a b h
    have hab : w a = w b := (hf a).symm.trans ((congrArg v h).trans (hf b))
    rw [hg a _ hab, hg b _ rfl] at h
    exact congrArg Subtype.val ((e (w b)).injective (Subtype.ext h))
  let π := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,rfl⟩)
  refine ⟨⟨π,funext hf⟩, ?_⟩
  funext j
  apply Equiv.ext
  intro a
  exact Subtype.ext (hg a.val _ a.property)

private lemma fibre_card (w : Word s m) (j : Fin s) : Fintype.card (Fibre w j) = freq w j :=
  Fintype.card_subtype _

private lemma perm_count {x : ListX s u} {v w : Word s m} (hv : Meets v x) (hw : Meets w x) :
    (univ.filter fun π : Shuffle m => v ∘ π = w).card =
      ∏ j, ((x j).val + 2).factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.ofBijective _ (sections_bijective v w)),
    Fintype.card_pi]
  apply prod_congr rfl
  intro i _
  have he : Fintype.card (Fibre w i) = Fintype.card (Fibre v i) := by
    rw [fibre_card, fibre_card, hw i, hv i]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq he),fibre_card,hw i]

private lemma meets_perm {x : ListX s u} {v : Word s m} (hv : Meets v x)
    (π : Shuffle m) : Meets (v ∘ π) x := by
  intro i
  rw [← hv i, ← fibre_card, ← fibre_card]
  exact Fintype.card_congr (Equiv.subtypeEquiv π fun _ => Iff.rfl)

def simpleCount (m : ℕ) (x : ListX s u) :=
  ∑ w : Word s m, bit (Meets w x ∧ Simple w)

def factor (s m : ℕ) := (Fintype.card (Shuffle m) : ℝ) / 2^s

lemma factor_pos (s m : ℕ) : 0 < factor s m :=
  div_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)

/-- The number of orders and orientations of simple pairings with a fixed degree list. -/
lemma simple_count {x : ListX s u} {v : Word s m} (hv : Meets v x) :
    simpleCount m x = factor s m * product x * accept (pairs v) := by
  let C := (∏ j, (((x j).val + 2).factorial : ℝ))
  have hC : 0 < C := prod_pos fun _ _ => by positivity
  have hprod : product x = 2^s / C := by
    unfold product coeff C
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  have hsum : ∑ π, bit (Good (pairs v) π) = simpleCount m x * C := by
    calc
      _ = ∑ π : Shuffle m, bit (Simple (v ∘ π)) := by
        apply Fintype.sum_equiv (Equiv.inv _)
        intro π
        rw [good_iff]
        rfl
      _ = _ := by
        rw [← sum_fiberwise univ (fun π : Shuffle m => v ∘ π), simpleCount, sum_mul]
        apply sum_congr rfl
        intro w _
        by_cases hw : Meets w x
        · rw [sum_congr rfl (g := fun _ => bit (Simple w))
            (fun π hπ => by rw [(mem_filter.mp hπ).2]), sum_const, nsmul_eq_mul,
            perm_count hv hw, Nat.cast_prod]
          simp only [hw, true_and, C, mul_comm]
        have he : (univ.filter fun π : Shuffle m => v ∘ π = w) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun π hπ => hw ((mem_filter.mp hπ).2 ▸ meets_perm hv π)
        rw [he, sum_empty, bit_no (fun h => hw h.1), zero_mul]
  rw [factor,hprod,accept,avg,hsum]
  have hc : (Fintype.card (Shuffle m) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Shuffle m)).ne'
  field_simp

end

end CliqueSubdivisions.Simplicity
