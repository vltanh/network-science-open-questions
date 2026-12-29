module

public import SparseColours.PolygonMoment

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} {n m k l : ℕ} {S T U : Pattern V} {z : Word V}
variable [NeZero l] {f g : ZMod l ↪ V}

variable [Fintype V] {C : ℝ}

def overlapCap (l : ℕ) (C : ℝ) := 2^l * (l:ℝ)^l * C^l

lemma edge_power (V : Type) [Fintype V] (m k : ℕ) :
    edgeMean V m k ≤ (m/(lengthAll V:ℝ))^k := by
  rw [edgeMean,div_eq_mul_inv,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow _ _) (by positivity)

lemma overlap_bound (hl : 3 ≤ l) (hn : 2 ≤ Fintype.card V) (hC : 1 ≤ C)
    (hm : m/(lengthAll V:ℝ) ≤ C/Fintype.card V)
    (hf : U ⊆ polygon f) (hk : 0 < U.card) (hk' : U.card < l) :
    (extensions l U).card * edgeMean V (m-l) (l-U.card) ≤ overlapCap l C / Fintype.card V := by
  let x : ℝ := Fintype.card V
  let k := l-(U.card+1)
  have hx : 0 < x := cast_pos hn
  have hC' : 0 < C := by linarith
  have h : ((extensions l U).card:ℝ) ≤ (2^l*(l:ℝ)^l)*x^k := by
    unfold x k; exact_mod_cast partial_extensions hl hf hk hk'
  have hp : (m-l:ℕ)/(lengthAll V:ℝ) ≤ C/x := le_trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m l)) (by positivity)) hm
  have he := (edge_power V (m-l) (l-U.card)).trans (pow_le_pow_left₀ (by positivity) hp _)
  refine (mul_le_mul h he (by unfold edgeMean; positivity) (by positivity)).trans ?_
  rw [show l-U.card = k+1 by unfold k; omega,div_pow,pow_succ x]
  change _ ≤ _ / x
  unfold overlapCap
  field_simp
  exact pow_le_pow_right₀ hC (by unfold k; omega)

lemma extension_sum (hl : 3 ≤ l) (hn : 2 ≤ Fintype.card V) (hC : 1 ≤ C)
    (hm : m/(lengthAll V:ℝ) ≤ C/Fintype.card V)
    (hs : 2^l * overlapCap l C ≤ Fintype.card V) (f : ZMod l ↪ V) :
    ∑ U ∈ (polygon f).powerset, (extensions l U).card *
        edgeMean V (m-l) (l-U.card) ≤ polygonMean V m l + ((l:ℝ)^2+1) := by
  let B := overlapCap l C / Fintype.card V
  have hp := cast_pos hn
  have hC' : 0 < C := by linarith
  have hb : 0 ≤ B := by unfold B overlapCap; positivity
  have hy : 0 ≤ polygonMean V m l := by unfold polygonMean edgeMean; positivity
  have h₁ (U : Pattern V) (hU : U ∈ (polygon f).powerset) :
      (extensions l U).card * edgeMean V (m-l) (l-U.card) ≤
        (if U = ∅ then polygonMean V m l else 0) + (if U = polygon f then (l:ℝ)^2 else 0) + B := by
    have hz : U ⊆ polygon f := mem_powerset.mp hU
    by_cases he : U = ∅
    · subst U
      rw [ite_eq_left rfl]
      have ha : extensions (V:=V) l ∅ = univ := by simp [extensions]
      rw [ha,card_univ,Fintype.card_embedding_eq,ZMod.card,card_empty,Nat.sub_zero]
      refine le_trans ?_ (le_add_of_nonneg_right hb)
      refine le_trans ?_ (le_add_of_nonneg_right (by split <;> positivity))
      unfold polygonMean edgeMean
      gcongr
      exact Nat.sub_le m l
    by_cases he' : U = polygon f
    · subst U
      rw [ite_eq_left rfl,polygon_size hl,Nat.sub_self]
      have h' := full_extensions hl f
      simp only [edgeMean,Nat.descFactorial_zero,Nat.cast_one,pow_zero,mul_one,ite_eq_right he,
        zero_add]
      exact le_trans (by exact_mod_cast h') (le_add_of_nonneg_right hb)
    rw [ite_eq_right he,ite_eq_right he',zero_add,zero_add]
    exact overlap_bound hl hn hC hm hz (card_pos.mpr (ne_empty_iff_nonempty.mp he))
      (by rw [← polygon_size hl f]; exact card_lt_card ⟨hz,fun h => he' (Subset.antisymm hz h)⟩)
  refine (sum_le_sum h₁).trans ?_
  simp only [sum_add_distrib,sum_ite_eq',mem_powerset,empty_subset,Subset.rfl,ite_true,
    sum_const,card_powerset,polygon_size hl,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [add_assoc]
  apply add_le_add le_rfl
  apply add_le_add le_rfl
  unfold B
  rw [← mul_div_assoc,div_le_iff₀ hp,one_mul]
  exact hs

end SparseColours.Occ
