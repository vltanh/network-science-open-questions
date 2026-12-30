module

public import SparseColours.EarlyCost
public import SparseColours.CompactLaw
public import SparseColours.BudgetStability

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Early

open SparseColours.Occ
open Real (exp sqrt)

variable {n m q r j Γ R : ℕ} [NeZero q]

/-- Reducing the budget still leaves a median success if the mean has
enough room to cover the square-root cost of the reduction. -/
lemma early_median (hq : 3 ≤ q) (R : ℕ) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ᶠ n : ℕ in atTop, ∀ r s m : ℕ, s ≤ r → r ≤ R*n →
      W * sqrt n * (1 + (sqrt r - sqrt s)) ≤ meanAt q n r - m →
      failureProb (Fin n) q s m ≤ 1/2 := by
  let Γ := horizon q R
  obtain ⟨K,hK,hk⟩ := budget_stability Γ
  obtain ⟨D,hD,hd⟩ := mean_compare hq R
  obtain ⟨B,hB,hb⟩ := law_uniform hq R
  let W := max (margin B + 2*D) (K*sqrt Γ)
  have hW : margin B + 2*D ≤ W := le_max_left _ _
  refine ⟨W, by linarith only [margin_ge B,hD,hW],?_⟩
  filter_upwards [eventually_ge_atTop (2*Γ+2),hb] with n hn hv
  intro r s m hs hr hw
  have hg := hk (V:=Fin n) (by simp; omega) q hq s r (Γ*n) hs (by simp)
  rw [avg_sub,Nat.cast_mul,Real.sqrt_mul (by positivity)] at hg
  change iidMean q Γ n r - iidMean q Γ n s ≤ _ at hg
  have hd₁ := (abs_le.mp (hd n hn r hr)).1
  have hd₂ := (abs_le.mp (hd n hn s (hs.trans hr))).2
  have h₁ := mul_le_mul_of_nonneg_right hW (Real.sqrt_nonneg n)
  have h₂ := mul_le_mul_of_nonneg_right (show K*sqrt Γ ≤ W from le_max_right _ _)
    (mul_nonneg (Real.sqrt_nonneg n)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt (show (s:ℝ) ≤ r by exact_mod_cast hs))))
  have h₃ : margin B * sqrt n ≤ meanAt q n s - m := by
    change -_ ≤ iidMean q Γ n r - meanAt q n r at hd₁
    change iidMean q Γ n s - meanAt q n s ≤ _ at hd₂
    linarith only [hg,hd₁,hd₂,h₁,h₂,hw]
  have hm : (m:ℝ) ≤ meanAt q n s := by
    have hp := mul_nonneg (zero_le_one.trans (margin_ge B)) (Real.sqrt_nonneg n)
    linarith only [hp,h₃]
  have hl := hv s (hs.trans hr)
  exact away_chebyshev hB (by omega) (hl.prob m).1 h₃ (hl.below m hm)

private lemma sqrt_cost {r s : ℕ} (hs : s ≤ r) :
    (sqrt r - sqrt s) * sqrt r ≤ (r:ℝ) - s := by
  have hh := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (show (s:ℝ) ≤ r by exact_mod_cast hs)) (Real.sqrt_nonneg s)
  linarith only [hh,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) r),
    Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) s)]

private lemma choose_budget {W w x : ℝ} (hW : 1 ≤ W) (hn : 2 ≤ n) (hr : r ≤ R*n)
    (hw : 0 ≤ w) (h₁ : x ≤ r) (h₂ : x ≤ w * sqrt r / sqrt n)
    (hx : 4*W*(sqrt R+1)*sqrt n ≤ x) :
    ∃ s : ℕ, s ≤ r ∧ W * sqrt n * (1 + (sqrt r - sqrt s)) ≤ w ∧
      x / (4*W) ≤ (r:ℝ) - s := by
  have hW' : 0 < W := by linarith only [hW]
  have hn' : 1 ≤ sqrt (n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have h₃ : 4*W ≤ x := by
    refine le_trans ?_ hx
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hn')
    exact le_mul_of_one_le_right (by positivity) (by linarith [Real.sqrt_nonneg R])
  have hp : 0 < x := by linarith only [h₃,hW]
  have hpr := hp.trans_le h₁
  have h₄ : sqrt r ≤ sqrt R * sqrt n := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg R)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hr)
  have h₅ : x ≤ w * sqrt R := by
    refine h₂.trans ((div_le_iff₀ (by positivity : 0 < sqrt (n:ℝ))).mpr ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₄ hw
  have h₆ : 2*W*sqrt n ≤ w := by
    apply le_of_mul_le_mul_right _ (show 0 < sqrt (R:ℝ)+1 by positivity)
    have hh : 0 ≤ W * (sqrt R + 1) * sqrt n := by positivity
    linarith only [hx,h₅,hw,hh]
  let a := ⌊x/(2*W)⌋₊
  have ha : (a:ℝ) ≤ x/(2*W) := Nat.floor_le (by positivity)
  have ha' : a ≤ r := by
    have h := ha.trans ((div_le_self hp.le (by linarith : 1 ≤ 2*W)).trans h₁)
    exact_mod_cast h
  let s := r-a
  have hs : s ≤ r := Nat.sub_le _ _
  have he : (r:ℝ) - s = a := by unfold s; rw [Nat.cast_sub ha']; ring
  have hc := (sqrt_cost hs).trans (he.le.trans ha)
  have h₇ : 2*W*sqrt n*(sqrt r-sqrt s) ≤ w := by
    apply le_of_mul_le_mul_right _ (show 0 < sqrt (r:ℝ) by positivity)
    have hh := (le_div_iff₀ (by positivity : (0:ℝ) < sqrt n)).mp h₂
    have hh' := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 2*W)).mp hc)
      (Real.sqrt_nonneg n)
    linarith only [hh,hh']
  refine ⟨s,hs,by linarith only [h₆,h₇],?_⟩
  have hg : x/(2*W) < a+1 := Nat.lt_floor_add_one _
  rw [he,div_le_iff₀ (by positivity : 0 < 4*W)]
  linarith only [(div_lt_iff₀ (by positivity : 0 < 2*W)).mp hg,h₃]


lemma budget_tail (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, r ≤ R*n → ∀ m : ℕ, (m:ℝ) ≤ meanAt q n r →
        let u := min (r:ℝ) ((meanAt q n r - m) * sqrt r / sqrt n)
        failureProb (Fin n) q r m ≤ C * exp (-c * u^2 / n) := by
  obtain ⟨W,hW,hw⟩ := early_median hq R
  obtain ⟨Γ,B,_,hb⟩ := enclosures hq R
  let G := Γ+R
  let A := 1/(144*((G:ℝ)+1))
  let c := A/(4*W)^2
  let D := 4*W*(sqrt R+1)
  have hW' : 0 < W := by linarith only [hW]
  have hA : 0 < A := by unfold A; positivity
  have hc : 0 < c := by unfold c; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨c,max (2*(penalty G)^2) (exp (c*D^2)),hc,lt_of_lt_of_le (Real.exp_pos _)
    (le_max_right _ _),?_⟩
  filter_upwards [hw,hb,eventually_ge_atTop 2] with n h h' hn
  intro r hr m hm u
  have ht := h' r hr
  have hu := ht.upper
  have he := ht.full
  rw [Fintype.card_fin] at hu
  rw [lengthAll,Fintype.card_fin] at he
  have hn' : 0 < (n:ℝ) := by positivity
  have hmΓ : m ≤ Γ*n := by
    exact_mod_cast (show (m:ℝ) ≤ (Γ:ℝ)*n by linarith only [hm,hu,hn'])
  have hw' : 0 ≤ meanAt q n r - m := sub_nonneg.mpr hm
  have hu' : 0 ≤ u := by unfold u; positivity
  by_cases hx : D * sqrt n ≤ u
  · obtain ⟨s,hs,hsm,hsu⟩ := choose_budget hW hn hr hw' (min_le_left _ _) (min_le_right _ _) hx
    have hr' : r ≤ G*n := hr.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    have hm' : m ≤ G*n := hmΓ.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    refine (cost_gap hn hm' (hmΓ.trans he.le) hr' hs (h r s m hs hr hsm)).trans ?_
    apply mul_le_mul (le_max_left _ _) _ (Real.exp_pos _).le
      (le_trans (by positivity : 0 ≤ 2*(penalty G)^2) (le_max_left _ _))
    rw [Real.exp_le_exp]
    apply div_le_div_of_nonneg_right _ hn'.le
    calc
      _ ≤ -A * (u/(4*W))^2 := mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ (by positivity) hsu 2) (neg_nonpos.mpr hA.le)
      _ = _ := by unfold c; ring
  refine (ht.law.prob m).2.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.one_le_exp_iff]
  have he' := pow_le_pow_left₀ hu' (le_of_not_ge hx) 2
  rw [mul_pow,Real.sq_sqrt hn'.le] at he'
  rw [← neg_le_iff_add_nonneg,← neg_div,div_le_iff₀ hn']
  linarith only [mul_le_mul_of_nonneg_left he' hc.le]


end SparseColours.Early
