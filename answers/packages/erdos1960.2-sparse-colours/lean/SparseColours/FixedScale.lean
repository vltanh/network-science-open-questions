module

public import SparseColours.FixedDefs
public import Mathlib.Data.Nat.Choose.Cast

/-! Scaling finite witness counts by falling factorials at sparse edge densities. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

private def scaled (c : ℝ) (m t : ℕ) := c^t * (m.descFactorial t : ℝ)

/-- An additive falling-factorial estimate valid even if m is smaller than t. -/
private lemma scaled_bounds {n m : ℕ} {c d : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 2/n)
    (hd : c*m ≤ d) (hd' : d ≤ 1) (he : d-c*m ≤ 1/n) (t : ℕ) :
    0 ≤ scaled c m t ∧ scaled c m t ≤ d^t ∧ d^t - scaled c m t ≤ (t:ℝ)^2/n := by
  have hd₀ : 0 ≤ d := le_trans (by positivity) hd
  induction t with
  | zero => simp [scaled]
  | succ t ih =>
    obtain ⟨h₀,h₁,h₂⟩ := ih
    have hstep : scaled c m (t+1) = scaled c m t * (c*(↑(m-t : ℕ):ℝ)) := by
      rw [scaled,scaled,Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
      ring
    have hn : c*(↑(m-t : ℕ):ℝ) ≤ d :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) hc).trans hd
    have ha : d - c*(↑(m-t : ℕ):ℝ) ≤ (1+2*(t:ℝ))/n := by
      have hmt : (m:ℝ) ≤ (↑(m-t : ℕ):ℝ) + t := by exact_mod_cast (show m ≤ m-t+t by omega)
      rw [add_div,mul_div_right_comm]
      linarith only [he,mul_le_mul_of_nonneg_left hmt hc,
        mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg t)]
    rw [hstep,pow_succ,Nat.cast_succ]
    refine ⟨by positivity,mul_le_mul h₁ hn (by positivity) (by positivity),?_⟩
    have hb := (mul_le_of_le_one_right (sub_nonneg.mpr h₁) hd').trans h₂
    have hu := h₁.trans (pow_le_one₀ hd₀ hd')
    have hc₁ := (mul_le_of_le_one_left (sub_nonneg.mpr hn) hu).trans ha
    have heq : ((t:ℝ)+1)^2/n = (t:ℝ)^2/n + (1+2*(t:ℝ))/n := by ring
    rw [heq]
    linarith only [hb,hc₁]

private def ratio (n m k t : ℕ) :=
  scaled (1/n) m t * scaled (1/n) n k / scaled (2/(n:ℝ)^2) (n.choose 2) t

private lemma ratio_error {n m k t : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) (ht : 2*t^2 ≤ n) :
    |ratio n m k t - (m/(n:ℝ))^t| ≤ 2 * ((t:ℝ)^2 + (k:ℝ)^2) / n := by
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hd : (m:ℝ)/n ≤ 1 := (div_le_one hn₀).mpr (by exact_mod_cast hm)
  have hc : 1/(n:ℝ) ≤ 2/n := div_le_div_of_nonneg_right (by norm_num) hn₀.le
  have hx := scaled_bounds (m:=m) (by positivity) hc (le_of_eq (by ring)) hd
    (by ring_nf; positivity) t
  have hy := scaled_bounds (m:=n) (by positivity) hc (le_of_eq (by field_simp)) le_rfl
    (by field_simp; linarith) k
  rw [one_pow] at hy
  have he : 2/(n:ℝ)^2 * (n.choose 2:ℝ) = 1 - 1/n := by
    rw [Nat.cast_choose_two]
    field_simp
  have hz := scaled_bounds (m:=n.choose 2) (c:=2/(n:ℝ)^2) (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) hn₀ (by nlinarith)) (by rw [he]; simp)
    (le_refl (1:ℝ)) (by rw [he]; linarith) t
  rw [one_pow] at hz
  let x := scaled (1/n) m t
  let y := scaled (1/n) n k
  let z := scaled (2/(n:ℝ)^2) (n.choose 2) t
  let p := (m/(n:ℝ))^t
  have hp : p ≤ 1 := pow_le_one₀ (by positivity) hd
  have hp₀ : 0 ≤ p := hx.1.trans hx.2.1
  have hhalf : (1:ℝ)/2 ≤ z := by
    have hs : (t:ℝ)^2/n ≤ 1/2 := by
      rw [div_le_iff₀ hn₀]
      linarith only [show 2*(t:ℝ)^2 ≤ n by exact_mod_cast ht]
    unfold z
    linarith only [hz.2.2,hs]
  have hz₀ : 0 < z := by linarith
  have hb : |x*y-p*z| ≤ ((t:ℝ)^2 + (k:ℝ)^2) / n := by
    have h₁ : x * (1-y) ≤ (k:ℝ)^2/n :=
      (mul_le_of_le_one_left (sub_nonneg.mpr hy.2.1) (hx.2.1.trans hp)).trans hy.2.2
    have h₂ : p * (1-z) ≤ (t:ℝ)^2/n :=
      (mul_le_of_le_one_left (sub_nonneg.mpr hz.2.1) hp).trans hz.2.2
    have h₃ : x*y ≤ p := (mul_le_of_le_one_right hx.1 hy.2.1).trans hx.2.1
    have h₄ : p*z ≤ p := mul_le_of_le_one_right hp₀ hz.2.1
    have h₅ : p-x ≤ (t:ℝ)^2/n := hx.2.2
    rw [abs_le,add_div]
    constructor
    · linarith only [h₁,h₄,h₅]
    · linarith only [h₂,h₃,show 0 ≤ (k:ℝ)^2/n by positivity]
  change |x*y/z-p| ≤ _
  rw [show x*y/z-p = (x*y-p*z)/z by field_simp,abs_div,abs_of_pos hz₀,div_le_iff₀ hz₀]
  refine hb.trans ?_
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hhalf (by positivity))

private lemma leading_term {n : ℕ} (hn : 1 ≤ n) (m k a : ℕ) (P : ℝ) :
    (n:ℝ)^a * ((m.choose (k+a):ℝ) * ((n.choose k:ℝ) * P) /
      (2^(k+a) * (n.choose 2).descFactorial (k+a))) =
    P / ((k.factorial:ℝ) * (k+a).factorial) * ratio n m k (k+a) := by
  have h₁ : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h₂ : 0 < ((k+a).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  by_cases hz : (n.choose 2).descFactorial (k+a) = 0
  · simp [ratio,scaled,hz]
  have h₃ : 0 < ((n.choose 2).descFactorial (k+a):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  unfold ratio scaled
  rw [Nat.descFactorial_eq_factorial_mul_choose m, Nat.descFactorial_eq_factorial_mul_choose n k,
    Nat.cast_mul,Nat.cast_mul]
  simp only [div_pow,one_pow,pow_add]
  field_simp
  ring

variable (q : ℕ) [NeZero q] (u a : ℕ)

theorem coefficient_pos (ha : a ∈ excesses q u) {d : ℝ} (hd : 0 < d) :
    0 < coefficient q u a d := by
  obtain ⟨k,hk,hp⟩ := ha
  have h : 0 < (patterns q u a k:ℝ) := Nat.cast_pos.mpr hp
  unfold coefficient
  exact lt_of_lt_of_le (by positivity) (single_le_sum (fun _ _ => by positivity)
    (mem_range.mpr (Nat.lt_succ_of_le hk)))

theorem approximation :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 8*m ≤ n →
      |(n:ℝ)^a * firstMoment q u a n m - coefficient q u a (m/(n:ℝ))| ≤ C/n := by
  let D (k : ℕ) := (patterns q u a k:ℝ) / ((k.factorial:ℝ) * (k+a).factorial)
  let E (k : ℕ) := D k * (2 * ((↑(k+a:ℕ):ℝ)^2 + (k:ℝ)^2))
  have hp (k : ℕ) : 0 ≤ D k := by unfold D; positivity
  have he (k : ℕ) : 0 ≤ E k := by unfold E; have := hp k; positivity
  refine ⟨(∑ k ∈ range (2*a+1), E k) + 1,add_pos_of_nonneg_of_pos
    (sum_nonneg (fun k _ => he k)) zero_lt_one,?_⟩
  filter_upwards [eventually_ge_atTop (2*(3*a)^2+1)] with n hn
  intro m hm
  rw [firstMoment,coefficient,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Nat.cast_nonneg _))
  rw [div_eq_mul_inv (∑ k ∈ range (2*a+1), E k),sum_mul]
  apply sum_le_sum
  intro k hk
  rw [mem_range] at hk
  have ht : 2*(k+a)^2 ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : k+a ≤ 3*a) 2)).trans (by omega)
  rw [Nat.cast_ofNat, leading_term (by omega)]
  have hx := ratio_error (k:=k) (by omega) (by omega : m ≤ n) ht
  rw [show (patterns q u a k:ℝ) * (m/(n:ℝ))^(k+a) / ((k.factorial:ℝ) * (k+a).factorial) =
    D k * (m/(n:ℝ))^(k+a) by unfold D; ring]
  change |D k * _ - D k * _| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg (hp k)]
  exact (mul_le_mul_of_nonneg_left hx (hp k)).trans_eq (by unfold E; ring)

end SparseColours.Fixed
