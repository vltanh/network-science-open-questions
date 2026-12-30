module

public import SparseColours.DeviationWeight
public import SparseColours.Crossing

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Deviation

open SparseColours.Occ
open Real (exp)

variable {V : Type} [Fintype V] {n m u q k d : ℕ}

/-- Each occurrence can contribute to at most one set of an admissible family. -/
def admissible (F : Finset (Finset V)) : Prop :=
  (∀ S ∈ F, S.Nonempty) ∧ (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T)

def multiplier (S : Finset V) := (stepSize (Fintype.card V) S.card)⁻¹

private def hitSet (e : Pair V) (S : Finset V) : ℝ :=
  if e.val.1 ∈ S ∧ e.val.2 ∈ S then 1 else 0

def tilt (F : Finset (Finset V)) (x : Graph V) : ℝ :=
  ∏ S ∈ F, multiplier S ^ (insideSet S x).card

lemma tilt_nn (F : Finset (Finset V)) (x : Graph V) : 0 ≤ tilt F x :=
  prod_nonneg fun S _ => by unfold multiplier stepSize; positivity

private lemma tilt_step {F : Finset (Finset V)} (hf : admissible F)
    (e : Pair V) (x : Graph V) :
    tilt F (e ::ₘ x) ≤ (1 + ∑ S ∈ F, hitSet e S * multiplier S) * tilt F x := by
  let a (S : Finset V) := multiplier S ^
    (if e.val.1 ∈ S ∧ e.val.2 ∈ S then 1 else (0:ℕ))
  have he : tilt F (e ::ₘ x) = (∏ S ∈ F, a S) * tilt F x := by
    unfold tilt
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro S _
    unfold a insideSet
    rw [Multiset.filter_cons,Multiset.card_add,← pow_add]
    split <;> simp
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (tilt_nn _ _)
  have hp (S : Finset V) (_ : S ∈ F) : 0 ≤ hitSet e S * multiplier S := by
    unfold hitSet multiplier stepSize
    split <;> positivity
  by_cases h : ∃ S ∈ F, e.val.1 ∈ S ∧ e.val.2 ∈ S
  · obtain ⟨S,hS,hs⟩ := h
    rw [prod_eq_single_of_mem S hS]
    · have hh := single_le_sum hp hS
      have h₁ : hitSet e S = 1 := ite_eq_left hs
      rw [h₁,one_mul] at hh
      simp only [a,ite_eq_left hs,pow_one]
      linarith only [hh]
    · intro T ht hts
      have hn : e.val.1 ∉ T := fun hm => disjoint_left.mp (hf.2 _ ht _ hS hts) hm hs.1
      simp [a,hn]
  have he' : ∏ S ∈ F, a S = 1 := by
    apply prod_eq_one
    intro S hS
    have : ¬(e.val.1 ∈ S ∧ e.val.2 ∈ S) := fun hh => h ⟨S,hS,hh⟩
    simp [a,this]
  rw [he']
  exact le_add_of_nonneg_right (sum_nonneg hp)

private lemma single_avg (hn : 2 ≤ Fintype.card V) (S : Finset V) (hs : S.Nonempty) :
    avg (fun e => hitSet e S) * multiplier S ≤ (8:ℝ) / Fintype.card V * S.card := by
  have hn' : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs' : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  refine (mul_le_mul_of_nonneg_right (both_endpoints hn S)
    (show 0 ≤ multiplier S by unfold multiplier stepSize; positivity)).trans_eq ?_
  unfold multiplier stepSize
  field_simp

private lemma tilt_avg (hn : 2 ≤ Fintype.card V) {F : Finset (Finset V)}
    (hf : admissible F) (x : Graph V) :
    avg (fun e => tilt F (e ::ₘ x)) ≤
      exp ((8:ℝ) / Fintype.card V * ∑ S ∈ F, (S.card:ℝ)) * tilt F x := by
  have := pair_nonempty hn
  refine (avg_le (fun e => tilt_step hf e x)).trans ?_
  simp only [avg_mul,avg_add,avg_sum,avg_const]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (Real.add_one_le_exp _)) (tilt_nn F x)
  rw [add_comm, mul_sum]
  apply add_le_add_left
  exact sum_le_sum fun S hs => single_avg hn S (hf.1 _ hs)

/-- A product moment on disjoint sets, bounded before conditioning on simplicity. -/
lemma tilt_draws (hn : 2 ≤ Fintype.card V) (hm : 8*m ≤ Fintype.card V)
    {F : Finset (Finset V)} (hf : admissible F) :
    draws (tilt F) m 0 ≤ ∏ S ∈ F, exp (S.card:ℝ) := by
  let y := ∑ S ∈ F, (S.card:ℝ)
  let a := (8:ℝ)/Fintype.card V * y
  have hh (j : ℕ) : draws (tilt F) j 0 ≤ exp ((j:ℝ)*a) := by
    induction j with
    | zero => simp [draws,tilt,insideSet]
    | succ j ih =>
      rw [draws_succ]
      refine (draws_le (tilt_avg hn hf) j 0).trans ?_
      rw [draws_mul]
      refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_
      change exp a * exp (j*a) = _
      rw [← Real.exp_add,Nat.cast_succ]
      congr 1; ring
  rw [← Real.exp_sum]
  refine (hh m).trans (Real.exp_le_exp.mpr ?_)
  unfold a
  rw [← mul_assoc]
  refine mul_le_of_le_one_left (show 0 ≤ y by unfold y; positivity) ?_
  have hn' : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← mul_div_assoc,div_le_iff₀ hn',one_mul,mul_comm]
  exact_mod_cast hm


end SparseColours.Deviation
