module

public import CliqueSubdivisions.PivotLabels
public import CliqueSubdivisions.ArmsCount

/-! A bounded maximum degree and small surplus fraction give a uniform
lower bound for the proportion of simple shuffles. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity

variable {m n R D s u : ℕ} {v : Word s m} {H : SimpleGraph (Fin R)}

lemma branches_bound (hv : ∀ i, 2 ≤ freq v i) (hm : 2*m = 2*s+u) :
    u ≤ (branches v).card := by
  have he : u = ∑ j, (freq v j - 2) :=
    Nat.add_left_cancel (hm.symm.trans (sum_extra v hv))
  rw [he, card_eq_sum_card_fiberwise (f := v) (t := univ) (fun i _ => mem_univ _)]
  apply sum_le_sum
  intro j _
  by_cases hj : freq v j = 2
  · simp [hj]
  refine (Nat.sub_le _ 2).trans (card_le_card ?_)
  intro i hi
  have he' := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,he'⟩
  rw [he']
  exact hj

lemma accept_low (hf : Fit H D v) (hm : 2*m = 2*s+u)
    (hs : 32 ≤ s) (hu : 160*(D+1)*u ≤ s) : 1/16 ≤ accept (pairs v) := by
  obtain ⟨x,ht,hv⟩ := list_of_word hm hf.low
  have hsm : s ≤ m := by omega
  obtain ⟨a,ha,hsub⟩ := allocate x ht hm hsm
  have hc : cost x ≤ ((D:ℝ)+1)*u := by
    rw [← show (∑ i, ((x i).val:ℝ)) = (u:ℝ) by exact_mod_cast ht, mul_sum]
    apply sum_le_sum
    intro i _
    have hl := hf.high i
    rw [hv i] at hl
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (x i).val + 3 ≤ D+1 by omega))
      (by positivity)
  have he := allocated_loss ha hsub hs
  rw [slots_eq] at he
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hu' : 160*((D:ℝ)+1)*u ≤ m := by exact_mod_cast hu.trans hsm
  have hle : 10 * cost x / (2 * m) ≤ 1/16 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hsame := mul_left_cancel₀ (mul_pos (factor_pos _ _) (product_pos x)).ne'
    ((simple_count ha).symm.trans (simple_count hv))
  rw [← hsame]
  linarith [baseline_pos hsm hs]

lemma simple_shuffle (π : Shuffle m) (h : Good (pairs v) π) : Simple (v ∘ π.symm) := by
  have hn (a : Slot m) : v a ≠ v (mate π a) := by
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
  have he₁ : v a = v b := congrArg Prod.fst he
  have he₂ : v (mate π a) = v (mate π b) := by
    simpa [a,b,mate,oriented] using congrArg Prod.snd he
  have h₁ : a ≠ mate π b := fun h => hn b (he₁.symm.trans (congrArg v h))
  have h₂ : b ≠ mate π a := fun h => hn a (he₁.trans (congrArg v h))
  exact h.2 (a,b) ((mem_pairs _ _).mpr ⟨hab,he₁⟩) (mate π a,mate π b)
    ((mem_pairs _ _).mpr ⟨(mate_inj π).ne hab,he₂⟩) ⟨h₁,h₂,rfl,rfl⟩

lemma eligible_count (hf : Fit H D v) (hm : 2*m = 2*s+u)
    (hs : 32 ≤ s) (hu : 160*(D+1)*u ≤ s) :
    (Fintype.card (Shuffle m):ℝ) ≤
      (∑ π : Shuffle m, bit (Eligible (v ∘ π.symm))) * 16 := by
  have h := accept_low hf hm hs hu
  rw [accept,avg,div_le_div_iff₀ (by norm_num) (by positivity),one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right (sum_le_sum ?_) (by norm_num))
  intro π _
  by_cases hp : Good (pairs v) π
  · have he : Eligible (v ∘ π.symm) := ⟨simple_shuffle π hp,fun i =>
      (hf.low i).trans_eq (freq_change π v i).symm⟩
    rw [bit_yes hp,bit_yes he]
  rw [bit_no hp]
  exact bit_nonneg _

end

end CliqueSubdivisions.Pivot
