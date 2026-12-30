module

public import SparseColours.DeviationDefs
public import SparseColours.SlopeUpper

/-! Choosing the density of a small induced subgraph from the large-budget
asymptotic of the threshold. -/

@[expose] public section
open Filter Topology
noncomputable section

namespace SparseColours.Dense

open Occ

variable {q : ℕ} [NeZero q] {ε : ℝ}

private lemma choose_densities (hq : 3 ≤ q) (hε : 0 < ε) :
    ∃ D Γ : ℕ, 2 ≤ D ∧ 0 < Γ ∧ threshold q D < Γ ∧
      (Γ:ℝ) ≤ ((q:ℝ)+ε/2)*D := by
  have ht := (Slope.optimal hq).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he := ht.eventually_lt_const (show (q:ℝ) < q+ε/4 by linarith)
  have hf := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const
    (show 0 < ε/4 by positivity)
  obtain ⟨D,hD,h₁,h₂⟩ := ((eventually_ge_atTop 2).and (he.and hf)).exists
  refine ⟨D, ⌊threshold q D⌋₊+1, hD, by omega, ?_, ?_⟩
  · rw [Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  · have hp : 0 < (D:ℝ) := by positivity
    have hs : 0 ≤ threshold q D := by
      linarith only [(threshold_location q hq (Nat.cast_nonneg D)).1]
    have ha : threshold q D < ((q:ℝ)+ε/4)*D := (div_lt_iff₀ hp).mp h₁
    have hb := (div_lt_iff₀ hp).mp h₂
    rw [Nat.cast_succ]
    linarith only [ha,hb,Nat.floor_le hs]

private lemma ratio (d : ℕ) :
    Tendsto (fun n : ℕ => ((d*n:ℕ):ℝ)/n) atTop (𝓝 (d:ℝ)) := by
  simpa only [budget, ← Nat.cast_mul, Nat.floor_natCast] using
    budget_limit (Nat.cast_nonneg (α:=ℝ) d)

/-- With k of order u, the short internal prefix has a fixed edge density
above the crossing threshold for the larger budget Dk. -/
lemma internal (hq : 3 ≤ q) (hε : 0 < ε) :
    ∃ D Γ : ℕ, 0 < D ∧ 0 < Γ ∧ ∀ᶠ u : ℕ in atTop,
      ∃ k : ℕ, 4*Γ+4 ≤ k ∧ k ≤ u ∧ u ≤ D*k ∧
        ((Γ*k:ℕ):ℝ) ≤ ((q:ℝ)+ε)*u ∧ 1/2 ≤ failureProb (Fin k) q (D*k) (Γ*k) := by
  obtain ⟨D,Γ,hD,hΓ,ht,hg⟩ := choose_densities hq hε
  have hp : 0 < D := by omega
  have hf := (failure_sides q hq (Nat.cast_nonneg D) (ratio Γ) (ratio D)).2 ht
  have hh := hf.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)
  have hk : Tendsto (fun u => u/D+1) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b*D)] with u hu
    exact ((Nat.le_div_iff_mul_le hp).mpr hu).trans (Nat.le_succ _)
  have ha := (tendsto_const_div_atTop_nhds_zero_nat (Γ:ℝ)).eventually_lt_const
    (show 0 < ε/2 by positivity)
  refine ⟨D,Γ,hp,hΓ,?_⟩
  filter_upwards [hk.eventually (eventually_ge_atTop (4*Γ+4)), hk.eventually hh, ha,
    eventually_ge_atTop 1] with u hu hf' he hu'
  refine ⟨u/D+1, hu, Nat.div_lt_self hu' hD, (Nat.lt_mul_div_succ u hp).le, ?_, hf'.le⟩
  have h₁ := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (u/D))
  have h₂ : (D:ℝ) * ↑(u/D) ≤ u := by exact_mod_cast Nat.mul_div_le u D
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (q:ℝ)+ε/2 by positivity)
  have h₄ := (div_lt_iff₀ (by positivity : 0 < (u:ℝ))).mp he
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  linarith only [h₁,h₃,h₄]

end SparseColours.Dense
