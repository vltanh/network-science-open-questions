module

public import MayerRatios.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A local first-difference estimate from nonnegativity and a one-sided curvature bound. -/

@[expose] public section

namespace MayerRatios.Quant

open Filter Topology Finset
open scoped BigOperators Classical

noncomputable section


private theorem rise {u : ℕ → ℝ} {a : ℕ} {B : ℝ}
    (curv : ∀ j, a ≤ j → u (j+2) - u (j+1) ≤ u (j+1) - u j + B)
    (i : ℕ) (hi : a ≤ i) (k : ℕ) :
    u (i+k+1) - u (i+k) ≤ u (i+1) - u i + k * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← Nat.add_assoc]
    refine (curv (i+k) (by omega)).trans ?_
    linarith

/-- Bounds the slope at the central index by summing on either side. -/
theorem window {u : ℕ → ℝ} {n m : ℕ} {B : ℝ}
    (nonneg : ∀ j, 0 ≤ u j) (hm : m ≤ n) (hb : 0 ≤ B)
    (curv : ∀ j, n-m ≤ j → u (j+2) - u (j+1) ≤ u (j+1) - u j + B) :
    (m:ℝ) * |u (n+1) - u n| ≤ u n + m^2 * B := by
  have telesc (i : ℕ) :
      ∑ j ∈ range m, (u (i+j+1) - u (i+j)) = u (i+m) - u i := by
    simpa only [Nat.add_zero, ← Nat.add_assoc] using sum_range_sub (fun j => u (i+j)) m
  have hl : ∑ _j ∈ range m, (u (n+1) - u n - m * B) ≤
      ∑ j ∈ range m, (u (n-m+j+1) - u (n-m+j)) := by
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    have e := rise curv (n-m+j) (by omega) (m-j)
    rw [show n-m+j+(m-j) = n by omega] at e
    have w := mul_le_mul_of_nonneg_right
      (show (↑(m-j):ℝ) ≤ m by exact_mod_cast Nat.sub_le m j) hb
    linarith
  have hr : ∑ j ∈ range m, (u (n+j+1) - u (n+j)) ≤
      ∑ _j ∈ range m, (u (n+1) - u n + m * B) := by
    refine sum_le_sum fun j hj => ?_
    exact (rise curv n (by omega) j).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (mem_range.mp hj).le) hb) _)
  rw [sum_const, card_range, nsmul_eq_mul, telesc, Nat.sub_add_cancel hm] at hl
  rw [sum_const, card_range, nsmul_eq_mul, telesc] at hr
  rw [← abs_of_nonneg (show (0:ℝ) ≤ m by positivity), ← abs_mul, abs_le, abs_of_nonneg (by positivity : (0:ℝ) ≤ m)]
  constructor
  · nlinarith only [hr, nonneg (n+m)]
  · nlinarith only [hl, nonneg (n-m)]

theorem logScale :
    Tendsto (fun n : ℕ => Real.log (n+1:ℝ) / Real.sqrt (n+1:ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (r := (1:ℝ)/2) (by norm_num)).tendsto_div_nhds_zero
  simp only [← Real.sqrt_eq_rpow] at h
  exact h.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

private theorem width {n : ℕ} (hn : 1 ≤ n) {R L : ℝ}
    (hR : 1 ≤ R) (hsq : R^2 = (n:ℝ) + 1)
    (hL : 1 ≤ L) (hsmall : L / R ≤ 1/8) :
    let m := ⌈R * L⌉₊
    R * L ≤ m ∧ (m:ℝ) ≤ 2 * (R * L) ∧ 2 * m ≤ n := by
  intro m
  have hlo : R * L ≤ m := Nat.le_ceil _
  have hhi : (m:ℝ) ≤ 2 * (R * L) := by
    have h₀ := Nat.ceil_lt_add_one (show 0 ≤ R * L by positivity)
    have h₁ := one_le_mul_of_one_le_of_one_le hR hL
    unfold m
    linarith
  refine ⟨hlo, hhi, ?_⟩
  have h := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (show 0 < R by linarith)).mp hsmall) (show 0 ≤ R by linarith)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact_mod_cast (show (2:ℝ) * m ≤ n by nlinarith only [hsq,h,hn',hhi])

/-- A window of width of order square root times logarithm balances the
geometric loss and curvature correction. -/
theorem chooseWindow {n N : ℕ} {u : ℕ → ℝ} {A C L R : ℝ}
    (hn : 1 ≤ n) (hN : 2*N ≤ n) (hA : 0 < A)
    (hR : 1 ≤ R) (hsq : R^2 = (n:ℝ) + 1)
    (hL : 1 ≤ L) (hsmall : L / R ≤ 1/8)
    (nonneg : ∀ j, 0 ≤ u j) (hdef : u n ≤ C * L^2)
    (curv : ∀ j, N ≤ j → u (j+2) - u (j+1) ≤ u (j+1) - u j + A / (j+1:ℝ)) :
    |u (n+1) - u n| ≤ (C+8*A) * (L / R) := by
  let m := ⌈R * L⌉₊
  obtain ⟨hlo, hhi, hm⟩ := width hn hR hsq hL hsmall
  have hb : 0 ≤ 2 * A / (n + 1:ℝ) := by positivity
  have h := window (n := n) (m := m) nonneg (by omega) hb (by
    intro j hj
    refine (curv j (by omega)).trans (add_le_add_right ?_ _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnj : (n:ℝ) ≤ 2*j := by exact_mod_cast (show n ≤ 2*j by omega)
    linarith only [mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)+1 ≤ 2*(j+1)) hA.le])
  have hquad : (m:ℝ)^2 * (2*A / (n+1:ℝ)) ≤ 8 * A * L^2 := by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hhi 2) hb).trans (le_of_eq ?_)
    rw [← hsq]
    have hr : 0 < R := by linarith
    field_simp
    ring
  have hbound : (R * L) * |u (n+1) - u n| ≤ (C+8*A)*L^2 := by
    refine (mul_le_mul_of_nonneg_right hlo (abs_nonneg _)).trans (h.trans ?_)
    linarith only [hdef,hquad]
  have h₁ : 0 < L := by linarith
  have h₂ : 0 < R := by linarith
  rw [← mul_div_assoc, le_div_iff₀ h₂, ← mul_le_mul_iff_left₀ h₁]
  linarith only [hbound]

end

end MayerRatios.Quant
