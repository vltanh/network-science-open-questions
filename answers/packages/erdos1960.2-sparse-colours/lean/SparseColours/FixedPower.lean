module

public import SparseColours.FixedPowerBounds
public import SparseColours.VectorPlant
public import SparseColours.VectorEarly
public import SparseColours.Deviation

/-! Identifying the least excess by comparison at one positive density. -/

@[expose] public section

open Filter
open scoped Classical
noncomputable section

namespace SparseColours.Fixed
open Occ

private lemma exponent_le {a b : ℕ} {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c/(n:ℝ)^a ≤ C/(n:ℝ)^b) : b ≤ a := by
  by_contra! hba
  obtain ⟨M,hM⟩ := exists_nat_gt (C/c)
  obtain ⟨n,hh,hn,hk⟩ := (h.and ((eventually_ge_atTop 1).and (eventually_ge_atTop M))).exists
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hC : C < c*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp (hM.trans_le (Nat.cast_le.mpr hk))
  have hpow : (n:ℝ)^a * n ≤ (n:ℝ)^b := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hn' hba
  have he := (div_le_div_iff₀ (by positivity : 0 < (n:ℝ)^a)
    (by positivity : 0 < (n:ℝ)^b)).mp hh
  linarith only [he,mul_le_mul_of_nonneg_left hpow hc.le,
    mul_lt_mul_of_pos_right hC (by positivity : 0 < (n:ℝ)^a)]

private lemma sample_size {n D : ℕ} (hD : 128 ≤ D) (hn : D ≤ n) :
    1/(2*(D:ℝ)) * n ≤ (↑(n/D:ℕ) : ℝ) ∧ 128*(n/D) ≤ n ∧ n/D ≤ n.choose 2 := by
  have hd : 0 < D := by omega
  have hk : 1 ≤ n/D := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have hrem : n < (n/D+1)*D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have h' : n ≤ n/D * (2*D) := hrem.le.trans (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right D (by omega))
  refine ⟨?_, (Nat.mul_le_mul_right (n/D) hD).trans (Nat.mul_div_le n D),?_⟩
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    exact_mod_cast h'
  · exact (show n/D ≤ 1*n by have := Nat.div_le_self n D; omega).trans (many_edges (by omega)).le

private lemma identify (law : FixedBudget) (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (u : ℕ) (hu : 1 ≤ u) {a D : ℕ} (hD : 128 ≤ D) {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c/(n:ℝ)^a ≤ failureProb (Fin n) q (u-1) (n/D) ∧
      failureProb (Fin n) q (u-1) (n/D) ≤ C/(n:ℝ)^a) : leastExcess q u = a := by
  have hd : 0 < D := by omega
  obtain ⟨b,B,hb,_,hp⟩ := power_bounds law q hq u hu (show 0 < 1/(2*(D:ℝ)) by positivity)
  have hh : ∀ᶠ n : ℕ in atTop, c/(n:ℝ)^a ≤ B/(n:ℝ)^leastExcess q u ∧
      b/(n:ℝ)^leastExcess q u ≤ C/(n:ℝ)^a := by
    filter_upwards [h,hp,eventually_ge_atTop D] with n hx hy hn
    obtain ⟨h₁,h₂,_⟩ := sample_size hD hn
    specialize hy _ h₁ (by omega)
    exact ⟨hx.1.trans hy.2,hy.1.trans hx.2⟩
  exact le_antisymm (exponent_le hc (hh.mono fun _ h => h.1))
    (exponent_le hb (hh.mono fun _ h => h.2))

theorem proper (law : FixedBudget) (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    leastExcess q 1 = paletteExcess q := by
  obtain ⟨D,hD⟩ := exists_nat_ge (max 128 (8*((q:ℝ)+1)*penalty 1))
  have hD' : 128 ≤ D := by exact_mod_cast (le_max_left _ _).trans hD
  obtain ⟨η,hη,hh⟩ := VectorLaw.early_lower hq D hD' ((le_max_right _ _).trans hD)
  refine identify law q hq 1 le_rfl hD' (C:=penalty 1*(2*((paletteExcess q).factorial:ℝ))) hη ?_
  filter_upwards [hh,eventually_ge_atTop D] with n hl hn
  obtain ⟨_,hm,hL⟩ := sample_size hD' hn
  refine ⟨hl,?_⟩
  simpa only [Fintype.card_fin,Nat.sub_self] using
    VectorLaw.early_simple (V:=Fin n) (m:=n/D) hq (by simp; omega)
      (by simpa) (by simpa [lengthAll])

theorem three (law : FixedBudget) (u : ℕ) (hu : 1 ≤ u) : leastExcess 3 u = 2*u := by
  obtain ⟨C,_,hC⟩ := Deviation.sparse_deviation.upper 3 le_rfl
  obtain ⟨c,δ,hc,hδ,hcl⟩ := Deviation.sparse_deviation.cliques
    (show 0 < 1/(2*(128:ℝ)) by norm_num)
  have hu' : 0 < (u:ℝ) := by positivity
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (u:ℝ)).eventually_lt_const hδ
  refine identify law 3 le_rfl u hu (D:=128) le_rfl (C:=(C/(u:ℝ))^u)
    (show 0 < (c/(u:ℝ))^u by positivity) ?_
  filter_upwards [hC,hcl,ht,eventually_ge_atTop 128,eventually_ge_atTop u,
    eventually_ge_atTop (u^4)] with n h₁ h₂ hδn hn hu₁ hpow
  obtain ⟨ha,hb,hL⟩ := sample_size (D:=128) le_rfl hn
  have hsmall : (u:ℝ) ≤ δ*n := ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hδn).le
  have hl := h₂ _ _ hu hsmall ha hL
  have hh := h₁ u (n/128) hu hu₁ (by omega)
  have he : earlyRate 3 n u = 1/((n:ℝ)^2*u) := by
    rw [earlyRate,ite_eq_left rfl]
    apply max_eq_right
    field_simp
    exact_mod_cast hpow
  rw [he,← div_eq_mul_one_div] at hh
  have heq (v : ℝ) : (v/((n:ℝ)^2*u))^u = (v/(u:ℝ))^u/(n:ℝ)^(2*u) := by
    rw [pow_mul,← div_pow,div_mul_eq_div_div_swap]
  rw [heq] at hl hh
  exact ⟨hl,hh⟩

end SparseColours.Fixed
