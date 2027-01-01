module

public import CliqueSubdivisions.ShortFront
public import CliqueSubdivisions.ShortBudget
public import CliqueSubdivisions.ShortPotential

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Short

variable {Ω I V α : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
  {H : Finset Ω} {R U : Finset I} {P : Ω → I → I} {f : I → V} {root : α → I}
  {L : V → Option α} {F : α → Finset I} {a : α} {i j : I}
variable {D A N K b T J c t k d h : ℕ} {lam τ ρ : ℝ}

lemma Budget.base_range (hb : Budget D A N K b T J lam τ ρ) :
    1 ≤ base lam τ ∧ base lam τ ≤ 1+1/32 :=
  base_bounds hb.drift hb.small hb.rate hb.slow

lemma delay_nonneg (hb : Budget D A N K b T J lam τ ρ) : 0 ≤ delay b T lam τ := by
  have hq := hb.base_range.1
  unfold delay
  positivity

lemma delay_charge (hb : Budget D A N K b T J lam τ ρ) (hk : 0 < k) (hk' : k ≤ 4*b) :
    1 ≤ delay b T lam τ * potential (base lam τ) T k h := by
  have hq := hb.base_range.1
  have hp := hb.positive
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (potential_lower hq hk hk' T h) (delay_nonneg hb))
  unfold delay
  exact (div_mul_div_cancel₀ (by positivity : base lam τ ^ T ≠ 0)).ge.trans'
    (by rw [div_self (by positivity)])

variable [Fintype α]

/-- The variables t and c count exposures and collisions. -/
structure Stage (D A N K b t c : ℕ) (f : I → V) (R U : Finset I)
    (F : α → Finset I) : Prop where
  remaining : R.card + 2*t = N
  bounded : ∀ a, (F a).card ≤ 4*b
  dirty : R.card ≤ U.card + D * (A + (∑ a, (F a).card) + 2*c)
  available : K ≤ (big f U).card + D * (A + (∑ a, (F a).card) + 2*c)
  upper : (big f U).card ≤ K

lemma Stage.free (st : Stage D A N K b t c f R U F) (hc : c ≤ b)
    (ha : Fintype.card α = A) :
    R.card ≤ U.card + loss D A b ∧ K ≤ (big f U).card + loss D A b := by
  have h : (∑ a, (F a).card) ≤ A*(4*b) := by
    refine (sum_le_sum (s := univ) (fun a _ => st.bounded a)).trans_eq ?_
    rw [sum_const,card_univ,ha,smul_eq_mul]
  have h' := Nat.mul_le_mul_left D (show A + (∑ a, (F a).card) + 2*c ≤
    A + A*(4*b) + 2*b by omega)
  exact ⟨st.dirty.trans (Nat.add_le_add_left h' _),st.available.trans (Nat.add_le_add_left h' _)⟩

/-- Conditional probabilities for a discovery, a collision and an unstarted port. -/
structure Rates (A b : ℕ) (lam ρ : ℝ) (f : I → V) (S U : Finset I) : Prop where
  pos : 0 < S.card
  sub : U ⊆ S
  fresh : S.card*lam ≤ ((big f U).card:ℝ)
  hit : ((S.card:ℝ)-U.card) ≤ S.card*ρ
  guard : (A:ℝ)*b ≤ S.card*ρ

lemma Stage.rates (st : Stage D A N K b t c f R U F)
    (hb : Budget D A N K b T J lam τ ρ) (ha : Fintype.card α = A)
    (ht : t ≤ trials A b T) (hc : c ≤ b) (hi : i ∈ R) (hu : U ⊆ R.erase i) :
    Rates A b lam ρ f (R.erase i) U := by
  obtain ⟨hd,hK⟩ := st.free hc ha
  have h := st.remaining
  have h₁ := card_erase_of_mem hi
  have h₂ := hb.room
  have he : (N:ℝ) ≤ 2 * (R.erase i).card := by exact_mod_cast (show N ≤ 2*(R.erase i).card by omega)
  have he' : ((R.erase i).card:ℝ) ≤ N := by exact_mod_cast (show (R.erase i).card ≤ N by omega)
  have h₃ := mul_le_mul_of_nonneg_right he hb.nonneg
  refine ⟨by omega,hu,?_,?_,?_⟩
  · have hf : (K:ℝ) ≤ (big f U).card + ((loss D A b):ℝ) := by exact_mod_cast hK
    linarith only [mul_le_mul_of_nonneg_right he' hb.rate.le,hb.branches,hf]
  · have he'' : ((R.erase i).card:ℝ) ≤ U.card + ((loss D A b):ℝ) := by
      exact_mod_cast (card_le_card (erase_subset i R)).trans hd
    linarith only [he'',h₃,hb.hits]
  linarith only [h₃,hb.protect]

lemma Stage.succ (st : Stage D A N K b t c f R U F)
    {U' : Finset I} {F' : α → Finset I} (hi : i ∈ R) (hj : j ∈ R.erase i)
    (hf : ∀ a, (F' a).card ≤ 4*b)
    (hx : (Arms.rest R i j).card + U.card ≤ R.card + U'.card + (if j ∈ big f U then D else 0))
    (hy : (big f U).card ≤ (big f U').card + (if j ∈ big f U then D else 0))
    (hz : (big f U').card ≤ (big f U).card)
    (ht : (∑ a, (F a).card) + (if j ∈ big f U then 1 else 0) ≤
      (∑ a, (F' a).card) + (if j ∈ U then 0 else 2)) :
    Stage D A N K b (t+1) (c + if j ∈ U then 0 else 1) f (Arms.rest R i j) U' F' := by
  have he := Nat.mul_le_mul_left D
    (show A + (∑ a, (F a).card) + 2*c + (if j ∈ big f U then 1 else 0) ≤
      A + (∑ a, (F' a).card) + 2*(c + if j ∈ U then 0 else 1) by
        split_ifs at * <;> omega)
  rw [Nat.mul_add D _ (if j ∈ big f U then 1 else 0),mul_ite,mul_one,mul_zero] at he
  have hr := st.remaining
  have hd := st.dirty
  have ha := st.available
  have hp := Arms.rest_card hi hj
  exact ⟨by omega,hf,by omega,by omega,hz.trans st.upper⟩

end Short
end CliqueSubdivisions
