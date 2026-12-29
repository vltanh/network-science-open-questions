module

public import SparseColours.TwoTails

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n R Γ q r m : ℕ} [NeZero q] {C μ c δ u : ℝ}
open Real (sqrt exp)
variable {P : ℕ → ℝ}

open Filter Topology

lemma law_uniform (hq : 3 ≤ q) (R : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ r : ℕ, r ≤ R*n →
      CrossLaw (meanAt q n r) B n (failureProb (Fin n) q r) := by
  obtain ⟨Γ,B,hB,h⟩ := enclosures hq R
  refine ⟨B,hB,h.mono fun n hn r hr => ?_⟩
  simpa only [Fintype.card_fin] using (hn r hr).law

lemma away_chebyshev {B x p : ℝ} (hB : 0 < B) (hn : 1 ≤ n) (hp : 0 ≤ p)
    (hx : margin B * sqrt n ≤ x) (h : x^2*p ≤ B*n) : p ≤ 1/2 := by
  have h₁ : 2*B*n ≤ (margin B*sqrt n)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold margin
    linarith only [Real.sq_sqrt hB.le,Real.sqrt_nonneg B,hB]
  have h₂ : 0 ≤ margin B * sqrt n := by unfold margin; positivity
  have h₃ := (mul_le_mul_of_nonneg_right (h₁.trans (pow_le_pow_left₀ h₂ hx 2)) hp).trans h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*B*n)
  linarith only [h₃]

lemma compact_law (hq : 3 ≤ q) (R : ℕ) (A : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n → ∀ m : ℕ,
      let z := ((m:ℝ) - meanAt q n r) / sqrt n
      let p := failureProb (Fin n) q r m
      (-A ≤ z → a ≤ p) ∧ (z ≤ A → a ≤ 1-p) := by
  obtain ⟨B,hB,hv⟩ := law_uniform hq R
  obtain ⟨c,C,δ,hc,hC,hδ,hh⟩ := two_tails q hq R
  let D := max A (margin B)
  have hD : 0 < D := by unfold D; linarith only [le_max_right A (margin B),margin_ge B]
  let a := min (1/2) (c * exp (-C*D^2))
  refine ⟨a,by unfold a; positivity,?_⟩
  filter_upwards [hv,hh,root_scale D hδ,eventually_ge_atTop 1] with n h hn hs hn'
  intro r hr m z p
  let y := (m:ℝ)-meanAt q n r
  have hp : 0 < sqrt n := by positivity
  have hd : margin B * sqrt n ≤ D * sqrt n :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
  have ha : A * sqrt n ≤ D * sqrt n :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le
  have hv' := h r hr
  have h₁ : a ≤ 1/2 := min_le_left _ _
  by_cases h₀ : |y| ≤ D * sqrt n
  · have hu : y^2/n ≤ D^2 := by
      have he := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
      rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)] at he
      exact (div_le_iff₀ (by positivity)).mpr he
    have hw : a ≤ min p (1-p) := (min_le_right _ _).trans
      ((mul_le_mul_of_nonneg_left (Real.exp_monotone (mul_le_mul_of_nonpos_left hu
        (neg_nonpos.mpr hC.le))) hc.le).trans (hn r hr m (h₀.trans hs)).1)
    exact ⟨fun _ => (le_min_iff.mp hw).1,fun _ => (le_min_iff.mp hw).2⟩
  have hh' : D * sqrt n < |y| := lt_of_not_ge h₀
  have hy := (hv'.prob m)
  have hg : 0 < D * sqrt n := by positivity
  rcases lt_abs.mp hh' with ht|ht
  · have he := away_chebyshev hB hn' (sub_nonneg.mpr hy.2) (hd.trans ht.le)
      (hv'.above m (sub_nonneg.mp (hg.trans ht).le))
    refine ⟨fun _ => by unfold p; linarith only [h₁,he],fun hz => ?_⟩
    exact (ht.not_ge (((div_le_iff₀ hp).mp hz).trans ha)).elim
  · have he : D*sqrt n < meanAt q n r - m := by unfold y at ht; linarith only [ht]
    have hu := away_chebyshev hB hn' hy.1 (hd.trans he.le)
      (hv'.below m (sub_nonneg.mp (hg.trans he).le))
    refine ⟨fun hz => ?_,fun _ => by unfold p; linarith only [hu,h₁]⟩
    have hl := (le_div_iff₀ hp).mp hz
    linarith only [he,hl,ha]

theorem floor_probability (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ R →
      c ≤ failureProb (Fin n) q ⌊s*n⌋₊ ⌊threshold q s*n⌋₊ := by
  obtain ⟨D,hD,h⟩ := uniform_upper hq R
  obtain ⟨a,ha,hh⟩ := compact_law hq R (D+2)
  refine ⟨a,ha,?_⟩
  filter_upwards [hh,eventually_ge_atTop 1] with n hn hn'
  intro s hs hs'
  apply (hn _ (budget_le hs' n) _).1
  apply (le_div_iff₀ (by positivity)).mpr
  have hl := Nat.lt_floor_add_one (threshold q s * n)
  unfold budget at *
  linarith only [h s hs hs' n,hl,sqrtn_one hn']

end SparseColours.Occ
