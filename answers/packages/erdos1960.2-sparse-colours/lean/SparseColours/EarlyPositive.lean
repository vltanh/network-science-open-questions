module

public import SparseColours.EarlyBudget

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Early

open SparseColours.Occ
open Real (exp sqrt)

variable {n m q r j Γ R : ℕ} [NeZero q]

private lemma early_next (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, a*n ≤ r → r ≤ R*n →
      ∀ m : ℕ, (m:ℝ) ≤ meanAt q n r →
        failureProb (Fin n) q r (m+1) ≤ C * exp (-c * (meanAt q n r - m)^2 / n) := by
  obtain ⟨c,C,hc,hC,hh⟩ := budget_tail q hq R
  obtain ⟨Γ,B,_,hv⟩ := enclosures hq R
  let b := min (a/((Γ:ℝ)+1)) (sqrt a/2)
  let d := c * b^2
  have hb : 0 < b := by unfold b; positivity
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,max C (exp (4*d)),hd,lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  filter_upwards [hh,hv,eventually_ge_atTop 2] with n h h' hn
  intro r hr hr' m hm
  let w := meanAt q n r - m
  have hw : 0 ≤ w := sub_nonneg.mpr hm
  have ht := h' r hr'
  have hu := ht.upper
  rw [Fintype.card_fin] at hu
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpos : 0 < (n:ℝ) := by positivity
  by_cases hx : 2 ≤ w
  · have he : meanAt q n r - (↑(m+1):ℝ) = w-1 := by unfold w; push_cast; ring
    have h₁ : b*w ≤ (r:ℝ) := by
      refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hw) (le_trans ?_ hr)
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (Γ:ℝ)+1)]
      have hw' : w ≤ ((Γ:ℝ)+1)*n := by
        unfold w
        linarith only [hu,hn',Nat.cast_nonneg (α:=ℝ) m]
      linarith only [mul_le_mul_of_nonneg_left hw' ha.le]
    have h₂ : b*w ≤ (meanAt q n r - (↑(m+1):ℝ)) * sqrt r / sqrt n := by
      rw [he,le_div_iff₀ (by positivity : 0 < sqrt n)]
      have hh' := Real.sqrt_le_sqrt hr
      rw [Real.sqrt_mul ha.le] at hh'
      have hwb := mul_le_mul_of_nonneg_right (show b ≤ sqrt a/2 from min_le_right _ _) hw
      have hw' : b*w ≤ (w-1)*sqrt a := by
        linarith only [hwb,mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg a)]
      refine (mul_le_mul_of_nonneg_right hw' (Real.sqrt_nonneg n)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh' (by linarith only [hx])
    have hx' : (↑(m+1):ℝ) ≤ meanAt q n r := by linarith only [he,hx]
    refine (h r hr' _ hx').trans ?_
    apply mul_le_mul (le_max_left _ _) _ (Real.exp_pos _).le
      (hC.le.trans (le_max_left _ _))
    rw [Real.exp_le_exp]
    apply div_le_div_of_nonneg_right _ hpos.le
    have h₃ := pow_le_pow_left₀ (mul_nonneg hb.le hw) (le_min h₁ h₂) 2
    change _ ≤ -d * w^2
    unfold d
    linarith only [mul_le_mul_of_nonneg_left h₃ hc.le]
  refine (ht.law.prob (m+1)).2.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.one_le_exp_iff,← neg_le_iff_add_nonneg,← neg_div,div_le_iff₀ hpos]
  have hl : w^2 ≤ 4*(n:ℝ) := by linarith only [pow_le_pow_left₀ hw (le_of_not_ge hx) 2,hn']
  change -(-d*w^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hl hd.le]

lemma positive_budget (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, a*n ≤ r → r ≤ R*n →
      ∀ m : ℕ, (m:ℝ) ≤ meanAt q n r →
        let p := failureProb (Fin n) q r m
        let d := failureProb (Fin n) q r (m+1) - p
        max p (Real.sqrt n * d) ≤ C * Real.exp (-c * (meanAt q n r - m)^2 / n) := by
  obtain ⟨c,C,hc,hC,hh⟩ := early_next q hq R ha
  obtain ⟨Γ,B,_,hv⟩ := enclosures hq R
  obtain ⟨D,hD,hd⟩ := relative_mass Γ
  refine ⟨c/2,max C (sqrt (D*C)),by positivity,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hh,hv,hd,eventually_ge_atTop 2] with n h h' h'' hn
  intro r hr hr' m hm p d
  let z := (meanAt q n r - m)^2/n
  have hz : 0 ≤ z := by unfold z; positivity
  have hp := h r hr hr' m hm
  rw [mul_div_assoc] at hp ⊢
  have hu := (h' r hr').upper
  rw [Fintype.card_fin] at hu
  have hm' : m < Γ*n := by
    exact_mod_cast (show (m:ℝ) < (Γ:ℝ)*n by
      linarith only [hu,hm,show 0 < (n:ℝ) by positivity])
  apply max_le
  · refine ((failure_mono q (Fin n) r (Nat.le_succ m)).trans hp).trans ?_
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hc]) hz)) (Real.exp_pos _).le
      (hC.le.trans (le_max_left _ _))
  have he : (sqrt n)^2 * d^2 ≤ D*C * exp (-c*z) := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _),mul_assoc]
    exact (h'' m hm' q hq r).trans (mul_le_mul_of_nonneg_left
      ((min_le_left _ _).trans hp) hD.le)
  exact (root_upper (mul_pos hD hC) he).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)


end SparseColours.Early
