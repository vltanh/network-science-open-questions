module

public import CycleTrace.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CycleTrace

private theorem shiftedSeries (u : ℝ) (h : ℕ) (hp : 0 < u) (hl : u < 1) :
    Summable (fun l : ℕ => (l+1 : ℝ)^h * u^l) := by
  have hn : ‖u‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hp]
  have hS : Summable (fun l : ℕ => ((l+1:ℕ):ℝ)^h * u^(l+1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^h * u^n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one h hn)
  refine (hS.mul_right u⁻¹).congr ?_
  intro l
  change ((l+1:ℕ):ℝ)^h * u^(l+1) * u⁻¹ = (l+1 : ℝ)^h * u^l
  rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

/-- Geometric decay controls shifted tails with a polynomial weight. See `lem:tail`. -/
theorem powerTail (q u B : ℝ) (h b : ℕ) (f : ℕ → ℝ) (hu : 0 < u)
    (hq : u < q) (hb : 0 ≤ B)
    (hf : ∀ l : ℕ, |f l| ≤ B * (l+1 : ℝ)^h * u^l) :
    Summable (fun l : ℕ => f l / q^l) ∧
      ∃ C : ℝ, ∀ k : ℕ, ∀ p : ℕ → ℝ, (∀ l : ℕ, |p l| ≤ (l+1 : ℝ)^b) →
        Summable (fun l : ℕ => f (k+l) * p l / q^l) ∧
        |∑' l : ℕ, f (k+l) * p l / q^l| ≤ C * (k+1 : ℝ)^h * u^k := by
  have hQ := hu.trans hq
  have hS := shiftedSeries (u / q) (h+b) (div_pos hu hQ) (by
    rwa [div_lt_iff₀ hQ, one_mul])
  have hbound : ∀ k : ℕ, ∀ p : ℕ → ℝ, (∀ l : ℕ, |p l| ≤ (l+1 : ℝ)^b) →
      ∀ l : ℕ, ‖f (k+l) * p l / q^l‖ ≤
        B * (k+1 : ℝ)^h * u^k * ((l+1 : ℝ)^(h+b) * (u/q)^l) := by
    intro k p hp l
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hQ l)]
    calc
      _ ≤ B * ((k+l:ℕ) + 1 : ℝ)^h * u^(k+l) * (l+1 : ℝ)^b / q^l := by
        gcongr
        · exact hf _
        · exact hp _
      _ ≤ B * ((k+1 : ℝ)*(l+1 : ℝ))^h * u^(k+l) * (l+1 : ℝ)^b / q^l := by
        gcongr
        rw [Nat.cast_add]
        nlinarith [(show 0 ≤ (k : ℝ)*l by positivity)]
      _ = _ := by
        rw [mul_pow, pow_add, pow_add, div_pow]
        ring
  constructor
  · refine (hS.mul_left B).of_norm_bounded ?_
    intro l
    have hp : ∀ j : ℕ, |(1:ℝ)| ≤ (j+1:ℝ)^b := by
      intro j
      rw [abs_one]
      exact one_le_pow₀ (by simp)
    simpa using hbound 0 (fun _ => 1) hp l
  · refine ⟨B * ∑' l : ℕ, (l+1 : ℝ)^(h+b) * (u/q)^l, ?_⟩
    intro k p hp
    have hS' := hS.mul_left (B * (k+1 : ℝ)^h * u^k)
    have hp' := hbound k p hp
    have hs := hS'.of_norm_bounded hp'
    refine ⟨hs, ?_⟩
    rw [← Real.norm_eq_abs]
    have hn := Summable.of_nonneg_of_le (fun l => norm_nonneg _) hp' hS'
    refine (norm_tsum_le_tsum_norm hn).trans ?_
    refine (hn.tsum_le_tsum hp' hS').trans ?_
    rw [tsum_mul_left]
    exact le_of_eq (by ring)

/-- Reduction of unrestricted words preserves the radial exponential estimate. See `lem:radial`. -/
theorem radial (q t : ℝ) (hq : 0 < q) (ht : 0 < t) (hle : t ≤ q)
    (F : ℕ → ℕ → ℝ) (h0 : ∀ j, F 0 j = (t/q)^j)
    (hz : ∀ l, F (l+1) 0 = (q+1) * F l 1)
    (hs : ∀ l j, F (l+1) (j+1) = F l j + q * F l (j+2)) :
    ∀ l j, F l j ≤ (t+q/t)^l * (t/q)^j := by
  intro l
  induction l with
  | zero => intro j; rw [h0, pow_zero, one_mul]
  | succ l ih =>
    intro j
    cases j with
    | zero =>
      rw [hz, pow_zero, mul_one, pow_succ]
      calc
        _ ≤ (q+1)*((t+q/t)^l * (t/q)^1) := by gcongr; exact ih 1
        _ = (t+q/t)^l * (t + t/q) := by field_simp
        _ ≤ _ := by
          have hle' : t / q ≤ q / t := by
            rw [div_le_div_iff₀ hq ht]
            exact mul_self_le_mul_self ht.le hle
          gcongr
    | succ j =>
      rw [hs]
      refine (add_le_add (ih j) (mul_le_mul_of_nonneg_left (ih (j+2)) hq.le)).trans ?_
      apply le_of_eq
      rw [pow_succ _ l, pow_add _ j 2, pow_succ _ j]
      field_simp
      ring

/-- Reciprocal samples bound a function subject to a derivative estimate. See `lem:mesh`. -/
theorem mesh (N : ℕ) (L M : ℝ) (f : ℝ → ℝ) (hN : 0 < N) (hL : 0 ≤ L)
    (hc : 2*L ≤ (N : ℝ)^2) (h0 : |f 0| ≤ 1)
    (hg : ∀ n ≥ N, |f (1/(n:ℝ))| ≤ 1)
    (hl : ∀ x ∈ Set.Icc 0 (1/(N:ℝ)), ∀ y ∈ Set.Icc 0 (1/(N:ℝ)),
      |f x - f y| ≤ L * M * |x-y|)
    (hm : ∃ x ∈ Set.Icc 0 (1/(N:ℝ)), M = |f x|) : M ≤ 2 := by
  obtain ⟨x, hx, hmx⟩ := hm
  rcases eq_or_lt_of_le hx.1 with he | hpos
  · rw [hmx, ← he]
    linarith
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let n := ⌊1/x⌋₊
  have hn : N ≤ n := Nat.le_floor <| (le_div_iff₀ hpos).mpr <| by
    rw [mul_comm]
    exact (le_div_iff₀ hN').mp hx.2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hN.trans_le hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hy : 1/(n:ℝ) ∈ Set.Icc 0 (1/(N:ℝ)) :=
    ⟨by positivity, one_div_le_one_div_of_le hN' hnN⟩
  have hx1 : x ≤ 1/(n:ℝ) := by
    rw [le_div_iff₀ hn', mul_comm]
    exact (le_div_iff₀ hpos).mp (Nat.floor_le (by positivity : 0 ≤ 1/x))
  have hx2 : 1/((n:ℝ)+1) ≤ x := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one (1/x)) |>.le
  have hdist : |x - 1/(n:ℝ)| ≤ 1/(N:ℝ)^2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx1)]
    calc
      _ ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := sub_le_sub_left hx2 _
      _ = 1/((n:ℝ)*(n+1)) := by field_simp; ring
      _ ≤ _ := by
        rw [sq]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul hnN (by linarith) hN'.le hn'.le)
  have hM : 0 ≤ M := hmx.symm ▸ abs_nonneg _
  have hlip := hl x hx _ hy
  have hmax : M ≤ M/2 + 1 := calc
    M = |f x| := hmx
    _ ≤ |f x - f (1/(n:ℝ))| + |f (1/(n:ℝ))| := by
      simpa using abs_sub_le (f x) (f (1/(n:ℝ))) 0
    _ ≤ (N:ℝ)^2 / 2 * M * (1/(N:ℝ)^2) + 1 := by
      refine add_le_add (hlip.trans ?_) (hg n hn)
      have hL' : L ≤ (N:ℝ)^2/2 := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right hL' hM) hdist (abs_nonneg _)
        (mul_nonneg (hL.trans hL') hM)
    _ = _ := by field_simp
  linarith

end CycleTrace
