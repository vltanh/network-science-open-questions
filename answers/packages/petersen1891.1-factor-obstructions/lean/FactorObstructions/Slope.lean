module

public import FactorObstructions.Blend

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

/-- m is the last odd integer up to h. The two endpoint tests
give the exact admissible slope. -/
structure Envelope (d B s : ℝ) (h m : ℕ) : Prop where
  cap : 3 ≤ d
  floor : 1 ≤ B
  box : B ≤ 2
  compatible : B = 1 ∨ (h : ℝ) ≤ d
  size : 3 ≤ h
  last : m ≤ h ∧ h ≤ m+1 ∧ Odd m
  nonneg : 0 ≤ s
  first : s * B ≤ 2 * ((h : ℝ) - 2)
  final : s * (1 + m * (B - 1)) ≤ 2 * ((h : ℝ) - 2) + (d - 4) * ((m : ℝ) - 1)

namespace Envelope

variable {d B s : ℝ} {h m c a : ℕ} (p : Envelope d B s h m)

include p

lemma den : 0 < d * 1 + s := by linarith [p.cap,p.nonneg]

lemma width : s * (B - 1) ≤ d - 2 := by
  rcases p.compatible with hb|hd
  · rw [hb]
    linarith [p.cap]
  have ht := mul_le_mul_of_nonneg_left p.box p.nonneg
  linarith [p.first]

lemma width_even (hm : m < h) : s * (B - 1) ≤ d - 3 := by
  rcases p.compatible with hb|hd
  · rw [hb]
    linarith [p.cap]
  have hn : h = m + 1 := by have := p.last.2.1; omega
  have h₃ : (3 : ℝ) ≤ m := by
    have ho := p.last.2.2
    rw [Nat.odd_iff] at ho
    have := p.size
    exact_mod_cast (show 3 ≤ m by omega)
  rw [hn,Nat.cast_add,Nat.cast_one] at hd
  have h₄ : 4 ≤ d := by linarith
  have hc := p.final
  rw [hn,Nat.cast_add,Nat.cast_one] at hc
  have h₁ := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr p.floor)
  have h₂ := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr p.floor)
  have h₀ : 0 < 1 + m * (B - 1) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr p.floor))
  apply le_of_mul_le_mul_right _ h₀
  linarith [p.box]

lemma short (ha : 1 ≤ a) (hm : a ≤ m) :
    s * (1 + a * (B - 1)) ≤ 2 * ((h : ℝ) - 2) + (d - 4) * ((a : ℝ) - 1) := by
  have hl : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hr : (a : ℝ) ≤ m := by exact_mod_cast hm
  rcases le_total (s * (B-1)) (d-4) with he|he
  · linarith [p.first,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hl)]
  linarith [p.final,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hr)]

lemma interval (hc : h ≤ c) (ho : Odd a) (ha : a ≤ c) :
    s * (1 + a * (B - 1)) ≤ 2 * ((c : ℝ) - 2) + (d - 4) * ((a : ℝ) - 1) := by
  have hv : (h : ℝ) ≤ c := by exact_mod_cast hc
  by_cases hl : a ≤ m
  · have hn : 1 ≤ a := by rw [Nat.odd_iff] at ho; omega
    linarith [p.short hn hl]
  have hm : m + 2 ≤ a := by
    rw [Nat.odd_iff] at ho
    have hn := p.last.2.2
    rw [Nat.odd_iff] at hn
    omega
  have hm' : (m : ℝ) + 2 ≤ a := by exact_mod_cast hm
  have hm'' : (a : ℝ) ≤ c := by exact_mod_cast ha
  rcases p.last.1.eq_or_lt with he|he
  · have ht := p.final
    rw [← he] at ht
    linarith [mul_le_mul_of_nonneg_right p.width (sub_nonneg.mpr (by
      linarith : (m : ℝ) ≤ a))]
  have hg : (h : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast p.last.2.1
  linarith [p.final,mul_le_mul_of_nonneg_right (p.width_even he)
    (sub_nonneg.mpr (by linarith : (m : ℝ) ≤ a))]

end Envelope

lemma base_slack {d : ℝ} (hd : 3 ≤ d) {c a : ℕ} (hc : 2 ≤ c) (ho : Odd a) (ha : a ≤ c) :
    0 ≤ 2 * ((c : ℝ) - 2) + (d - 4) * ((a : ℝ) - 1) := by
  rw [Nat.odd_iff] at ho
  have hl : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hr : (a : ℝ) + 3 ≤ 2 * c := by exact_mod_cast (show a + 3 ≤ 2 * c by omega)
  linarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hl)]

end FactorObstructions.Graph
