module

public import SparseColours.Carry

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n R Γ q r m : ℕ} [NeZero q] {C μ : ℝ}
open Real (sqrt exp)

open Filter Topology

lemma root_scale {b : ℝ} (D : ℝ) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, D * sqrt n ≤ b*n := by
  filter_upwards [(charge_zero D).eventually_lt_const hb,eventually_ge_atTop 1] with n h hn
  rw [← charge_mul]
  exact mul_le_mul_of_nonneg_right h.le (by positivity)

structure Enclosure (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r Γ : ℕ) (C μ : ℝ) : Prop where
  lower : 3*(Fintype.card V:ℝ)/8 ≤ μ
  upper : μ + Fintype.card V ≤ (Γ:ℝ)*Fintype.card V
  law : CrossLaw μ C (Fintype.card V) (failureProb V q r)
  full : Γ*Fintype.card V < lengthAll V

lemma enclosures (hq : 3 ≤ q) (R : ℕ) :
    ∃ (Γ : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      Enclosure (Fin n) q r Γ C (meanAt q n r) := by
  obtain ⟨Γ,hΓ⟩ := exists_nat_gt (threshold q R + 1)
  obtain ⟨D,hD,hv⟩ := simple_variance q hq R
  have hl := ((iid_threshold hq (R:=0) (s:=0) le_rfl (by simp)).2).eventually_const_lt
    (show 3/8 < threshold q 0 by linarith only [initial_gap hq])
  have hu := ((iid_threshold hq (R:=R) (Nat.cast_nonneg R) le_rfl).2).eventually_lt_const
    (show threshold q R < Γ-1 by linarith only [hΓ])
  refine ⟨Γ,D,hD,?_⟩
  filter_upwards [hl,hu,eventually_ge_atTop (2*Γ+2)] with n hh hh' hn
  intro r hr
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn' : 2 ≤ Fintype.card (Fin n) := by simp; omega
  have hr' : r ≤ R * Fintype.card (Fin n) := by simpa
  have h₁ := (lt_div_iff₀ hp).mp hh
  have h₂ := (div_lt_iff₀ hp).mp hh'
  have hz : budget 0 n ≤ r := by simp [budget]
  have hb : r ≤ budget R n := by simpa [budget,← Nat.cast_mul] using hr
  constructor
  · rw [Fintype.card_fin]
    linarith only [h₁,mean_budget q n hz]
  · rw [Fintype.card_fin]
    linarith only [h₂,mean_budget q n hb]
  · rw [mean_full]
    exact simple_law q r (hv hn' r hr')
  · rw [lengthAll,Fintype.card_fin]
    exact many_edges hn

def margin (C : ℝ) := 2*sqrt C+1

lemma margin_ge (C : ℝ) : 1 ≤ margin C := by
  unfold margin
  linarith [Real.sqrt_nonneg C]

lemma concentration_band {P : ℕ → ℝ} {l u : ℕ} (hv : CrossLaw μ C n P)
    (hC : 0 < C) (hn : 1 ≤ n) (hl : (l:ℝ) ≤ μ - margin C*sqrt n)
    (hu : μ + margin C*sqrt n ≤ u) :
    1/2 ≤ P u - P l := by
  have he : 0 < margin C * sqrt n := by unfold margin; positivity
  have ht : 4*C*n ≤ (margin C*sqrt n)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold margin
    linarith only [Real.sq_sqrt hC.le,Real.sqrt_nonneg C]
  have hh {a p : ℝ} (ha : margin C * sqrt n ≤ a) (hp : 0 ≤ p) (h : a^2*p ≤ C*n) :
      p ≤ 1/4 := by
    have hw := (mul_le_mul_of_nonneg_right
      (ht.trans (pow_le_pow_left₀ he.le ha 2)) hp).trans h
    apply le_of_mul_le_mul_left _ (show 0 < 4*C*n by positivity)
    linarith only [hw]
  have h₁ := hh (by linarith : margin C * sqrt n ≤ μ-l) (hv.prob l).1
    (hv.below l (by linarith))
  have h₂ := hh (by linarith : margin C * sqrt n ≤ u-μ) (sub_nonneg.mpr (hv.prob u).2)
    (hv.above u (by linarith))
  linarith only [h₁,h₂]


variable {V : Type} [Fintype V]

def bandwidth (C : ℝ) := 2*(margin C+1)

lemma bandwidth_pos (C : ℝ) : 0 < bandwidth C := by
  unfold bandwidth
  linarith only [margin_ge C]

lemma centre_band (hv : Enclosure V q r Γ C μ) (hn : 4 ≤ Fintype.card V)
    (hC : 0 < C) (hs : (margin C+1)*sqrt (Fintype.card V) ≤ Fintype.card V/8) :
    let n : ℝ := Fintype.card V
    ∃ l k : ℕ, l+k ≤ Γ*Fintype.card V ∧ Fintype.card V ≤ 4*l ∧
      (l:ℝ) ≤ μ ∧ μ ≤ (l+k:ℕ) ∧ (k:ℝ) ≤ bandwidth C * sqrt n ∧
      1/2 ≤ failureProb V q r (l+k) - failureProb V q r l := by
  intro n
  have hn' : 4 ≤ n := by unfold n; exact_mod_cast hn
  have he : 1 ≤ sqrt n := sqrtn_one (by omega)
  have hp : 0 < margin C * sqrt n := by have := margin_ge C; positivity
  have h₁ : 3*n/8 ≤ μ := hv.lower
  have h₂ : μ+n ≤ (Γ:ℝ)*n := hv.upper
  change (margin C+1)*sqrt n ≤ n/8 at hs
  let l := ⌊μ - margin C*sqrt n⌋₊
  let u := ⌊μ + margin C*sqrt n⌋₊ + 1
  have hl : (l:ℝ) ≤ μ - margin C*sqrt n := Nat.floor_le (by linarith)
  have hl' : μ - margin C*sqrt n < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : μ + margin C*sqrt n ≤ u := by
    rw [show u = _+1 from rfl,Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have hu' : (u:ℝ) ≤ μ+margin C*sqrt n+1 := by
    rw [show u = _+1 from rfl,Nat.cast_succ]
    exact add_le_add (Nat.floor_le (by linarith)) le_rfl
  have hlu : l ≤ u := by exact_mod_cast (show (l:ℝ) ≤ u by linarith)
  refine ⟨l,u-l,?_⟩
  rw [Nat.add_sub_of_le hlu]
  refine ⟨?_,?_,by linarith,by linarith,?_,concentration_band hv.law hC (by omega) hl hu⟩
  · exact_mod_cast (show (u:ℝ) ≤ (Γ:ℝ)*(Fintype.card V:ℝ) by
      change (u:ℝ) ≤ Γ*n
      linarith)
  · exact_mod_cast (show (Fintype.card V:ℝ) ≤ 4*(l:ℝ) from
      (show n ≤ 4*(l:ℝ) by linarith))
  rw [Nat.cast_sub hlu,bandwidth]
  linarith

lemma centre_seed (hv : Enclosure V q r Γ C μ) (hn : 4 ≤ Fintype.card V)
    (hC : 0 < C) (hs : (margin C+1)*sqrt (Fintype.card V) ≤ Fintype.card V/8) :
    let n : ℝ := Fintype.card V
    let D := bandwidth C
    ∃ (h : ℕ) (β t : ℝ), h ≤ Γ*Fintype.card V ∧ |(h:ℝ)-μ| ≤ D*sqrt n ∧
      baseFlux Γ * n ≤ β ∧ 0 ≤ t ∧ t ≤ spread Γ D * sqrt n ∧
      seedMass Γ D / sqrt n ≤ massNear V q r β h t := by
  intro n D
  obtain ⟨l,k,hm,hl,hl',hu,hk,hw⟩ := centre_band hv hn hC hs
  obtain ⟨h,hh,hh',β,t,hb,ht,ht',ha⟩ := good_anchor q r hn (bandwidth_pos C) hm
    (hm.trans hv.full.le) hl hk hw
  refine ⟨h,β,t,by omega,?_,hb,ht,ht',ha⟩
  have h₀ : (l:ℝ) ≤ h := by exact_mod_cast hh
  have h₁ : (h:ℝ) < (l:ℝ)+k := by exact_mod_cast hh'
  rw [Nat.cast_add] at hu
  change (k:ℝ) ≤ D*sqrt n at hk
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁,hl',hu,hk]

end SparseColours.Occ
