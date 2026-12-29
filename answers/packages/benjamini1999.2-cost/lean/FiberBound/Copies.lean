module

public import FiberBound.Realize
public import FiberBound.Dispersion

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Layer

open Incidence
open scoped BigOperators

variable {Q : Type}

variable {A : Type} [Fintype A] [Fintype Q] (J : Finset Q) (P : A → Finset Q)

/-- Equalize the ordered pair weights by replicating labels. -/
def copies (a : A) : ℕ := ∏ b ∈ univ.erase a, (eligible J (P b)).card ^ 2

abbrev Indices := (Σ a : A, Fin (copies J P a)) × Equiv.Perm Q

def label (i : Indices J P) := chosen (P i.1.1) i.2

def rotation : Equiv.Perm Q →* Equiv.Perm (Indices J P) where
  toFun π := (Equiv.refl _).prodCongr (Equiv.mulLeft π)
  map_one' := Equiv.ext fun _ => Prod.ext rfl (one_mul _)
  map_mul' a b := Equiv.ext fun _ => Prod.ext rfl (mul_assoc a b _)

lemma rotation_label (a : Equiv.Perm Q) (i : Indices J P) :
    label J P (rotation J P a i) = chosen (label J P i) a :=
  choose_product _ _ _

lemma copies_pos (hP : ∀ a, (P a).card ≤ J.card) (a : A) :
    0 < copies J P a :=
  prod_pos fun b _ => pow_pos (card_pos.mpr (eligible_nonempty (hP b))) _

lemma label_all (hP : ∀ a, (P a).card ≤ J.card) (hs : ∃ a, (P a).card < J.card) :
    allLabels (label J P) J := by
  constructor
  · intro i
    rw [label,card_chosen]
    exact hP _
  · intro C hc
    obtain ⟨a,ha⟩ := hs
    obtain ⟨π,h⟩ := relabel_sub (show (P a).card ≤ C.card by omega)
    exact ⟨(⟨a,⟨0,copies_pos J P hP _⟩⟩,π),h⟩

lemma factor (f : A → Equiv.Perm Q → ℝ) :
    weight (label J P) J (fun i => f i.1.1 i.2) =
      (∏ a, ((eligible J (P a)).card:ℝ)^2) * ∑ a, ∑ π, f a π := by
  rw [weight,Fintype.sum_prod_type,Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have he : (copies J P a:ℝ) * ((eligible J (P a)).card:ℝ)^2 =
      ∏ b, ((eligible J (P b)).card:ℝ)^2 := by
    simp only [copies,Nat.cast_prod,Nat.cast_pow]
    exact prod_erase_mul _ _ (mem_univ _)
  simp only [size,label,card_move,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [← he,← mul_sum,mul_assoc]

lemma weight_mean (f : A → Equiv.Perm Q → ℝ) :
    weight (label J P) J (fun i => f i.1.1 i.2) =
      total (label J P) J * (𝔼 a, 𝔼 π, f a π) := by
  have ht : total (label J P) J =
      (∏ a, ((eligible J (P a)).card:ℝ)^2) *
      (Fintype.card A * (Fintype.card (Equiv.Perm Q):ℝ)) := by
    simpa only [total,sum_const,card_univ,nsmul_eq_mul,mul_one] using factor J P (fun _ _ => 1)
  rw [factor,ht,mul_assoc,mul_assoc,mul_left_comm (Fintype.card A:ℝ),
    Fintype.card_mul_expect,mul_sum (a := (Fintype.card (Equiv.Perm Q):ℝ))]
  simp only [Fintype.card_mul_expect]

lemma label_mix (w : ℝ) (h : ∀ Z : Equiv.Perm Q → Finset Q,
    (∀ σ, (Z σ).card ≤ J.card) →
      (𝔼 a, 𝔼 π, trials J (chosen (P a) π) (accepts (chosen (P a) π) Z)) ≤ w) :
    mixing (label J P) J w := by
  intro Z hz
  have he := weight_mean J P
    (fun a π => trials J (chosen (P a) π) (accepts (chosen (P a) π) Z))
  exact le_trans he.le (mul_le_mul_of_nonneg_left (h Z hz)
    (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) zero_le_one))

lemma label_density :
    weight (label J P) J (fun i => (label J P i).card) =
      total (label J P) J * (𝔼 a, ((P a).card:ℝ)) := by
  simpa only [label,card_chosen,Fintype.expect_const] using
    weight_mean J P (fun a _ => ((P a).card:ℝ))

variable {N : Type} [Fintype N] [Nonempty N] [Nonempty Q]

lemma mixture_example (u : N ↪ Q) (R : Finset N) (hr : 1 < R.card)
    (hn : R.card < Fintype.card N) (hq : R.card < Fintype.card Q)
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R' : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R' e S ∧ n < S.card ∧
      IsLUB (finiteScores R') a ∧ IsLUB (lawScores R' e) b ∧ 0 < a ∧
      a ≤ S.card ∧ S.card * a / (2*S.card-a) ≤ b ∧
      R.card / (Fintype.card N:ℝ) ≤ a/S.card ∧
      b/S.card < profile R + 3*error (R.map u) + δ := by
  let J := R.map u
  let P := common u R
  have hj : R.Nonempty := card_pos.mp (by omega)
  have hP : ∀ a, (P a).card ≤ J.card := common_le u R
  let : Nonempty (Indices J P) := ⟨(⟨(1,1),⟨0,copies_pos J P hP _⟩⟩,1)⟩
  have hl := label_all J P hP (common_lt u R hj hn)
  have hw := label_mix J P _ (mixture_bound u R hr hq)
  refine realize (label J P) J hj.map hl (rotation J P) (rotation_label J P) _ _ ?_ hw δ hδ n
  rw [label_density J P,show P = common u R by rfl,common_mean,show J.card = R.card from card_map _]
  unfold center
  ring

end Layer

end FiberBound
