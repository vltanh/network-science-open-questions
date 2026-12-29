module

public import SparseColours.LocalLower

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n R Γ q r m : ℕ} [NeZero q] {C μ c δ u : ℝ}
open Real (sqrt exp)
variable {P : ℕ → ℝ}

open Filter Topology

structure LocalBound (n : ℕ) (μ c C δ : ℝ) (P : ℕ → ℝ) : Prop where
  pos : 0 < c
  large : 0 < C
  width : 0 < δ
  step : ∀ m : ℕ, |(m:ℝ)-μ| ≤ δ*n →
      c * exp (-C * ((m:ℝ)-μ)^2 / n) / sqrt n ≤ P (m+1) - P m ∧
      P (m+1) - P m ≤ C / sqrt n

lemma local_controls (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n in atTop, ∀ r, r ≤ R*n →
      LocalBound n (meanAt q n r) c C δ (failureProb (Fin n) q r) := by
  obtain ⟨c,C,δ,hc,hC,hδ,h⟩ := local_mass q hq R
  exact ⟨c,C,δ,hc,hC,hδ,h.mono fun n hn r hr => ⟨hc,hC,hδ,hn r hr⟩⟩

lemma increase_lower {i j : ℕ} {a : ℝ} (h : i ≤ j)
    (hs : ∀ k : ℕ, i ≤ k → k < j → a ≤ P (k+1) - P k) :
    ((j:ℝ)-i) * a ≤ P j - P i := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [Nat.cast_succ]
    linarith only [ih (fun l hl hl' => hs l hl (by omega)),hs j hj (Nat.lt_succ_self j)]

lemma local_span (h : LocalBound n μ c C δ P) {i j : ℕ} (hij : i ≤ j)
    {s : ℝ} (hs : s ≤ δ*n)
    (hi : μ-s ≤ i) (hj : (j:ℝ) ≤ μ+s) :
    ((j:ℝ)-i) * (c * exp (-C * s^2/n) / sqrt n) ≤ P j - P i ∧
    P j - P i ≤ ((j:ℝ)-i) * (C / sqrt n) := by
  have hh (k : ℕ) (hl : i ≤ k) (hr : k < j) : |(k:ℝ) - μ| ≤ s := by
    rw [abs_le]
    have hl' : (i:ℝ) ≤ k := by exact_mod_cast hl
    have hr' : (k:ℝ) < j := by exact_mod_cast hr
    constructor <;> linarith only [hi,hj,hl',hr']
  constructor
  · apply increase_lower hij
    intro k hl hr
    have hk := hh k hl hr
    refine le_trans ?_ (h.step k (hk.trans hs)).1
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ h.pos.le
    apply Real.exp_monotone
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr h.large.le)
    rw [← sq_abs ((k:ℝ)-μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hk 2
  · have he := increase_lower (P:=fun a => -P a) (a:=-(C/sqrt n)) hij
      (fun k hl hr => by linarith only [(h.step k ((hh k hl hr).trans hs)).2])
    linarith only [he]

def blockLength (n : ℕ) := ⌊sqrt n⌋₊+1

lemma block_bounds (hn : 1 ≤ n) :
    sqrt n ≤ blockLength n ∧ (blockLength n:ℝ) ≤ 2*sqrt n := by
  rw [blockLength,Nat.cast_succ]
  refine ⟨(Nat.lt_floor_add_one _).le,?_⟩
  linarith only [Nat.floor_le (Real.sqrt_nonneg (n:ℝ)),sqrtn_one hn]


lemma block_risk (hc : 0 < c) (hC : 0 < C) (hn : 1 ≤ n) (z : ℝ) :
    c * exp (-8*C) * exp (-(2*C)*(z^2/n)) ≤
      (blockLength n:ℝ) * (c * exp (-C*(|z|+2*sqrt n)^2/n) / sqrt n) := by
  have h : (|z|+2*sqrt n)^2 ≤ 8*n + 2*z^2 := by
    nlinarith only [sq_nonneg (|z|-2*sqrt n),Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity),sq_abs z]
  have hn' : 0 < (n:ℝ) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (block_bounds hn).1 (by positivity))
  rw [mul_div_cancel₀ _ (show sqrt n ≠ 0 by positivity),mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply Real.exp_monotone
  field_simp
  linarith only [h]

lemma LocalBound.lower (h : LocalBound n μ c C δ P)
    (hn : 1 ≤ n) (hs : 2*sqrt n ≤ (n:ℝ)/8) (hs' : 2*sqrt n ≤ δ/2*n)
    (hl : 3*(n:ℝ)/8 ≤ μ) (hp : ∀ i, 0 ≤ P i ∧ P i ≤ 1)
    (hm : |(m:ℝ)-μ| ≤ min (1/8) (δ/2)*n) :
    c * exp (-8*C) * exp (-(2*C)*(((m:ℝ)-μ)^2/n)) ≤ min (P m) (1-P m) := by
  let k := blockLength n
  let s := |(m:ℝ)-μ|+2*sqrt n
  have ht : 0 ≤ (n:ℝ) := by positivity
  have hk : (k:ℝ) ≤ 2*sqrt n := (block_bounds hn).2
  have h₁ := hm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht)
  have h₂ := hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht)
  have h₃ : (k:ℝ) ≤ m := by linarith only [(abs_le.mp h₁).1,hl,hk,hs,ht]
  have h₄ : k ≤ m := by exact_mod_cast h₃
  have hb : s ≤ δ*n := by unfold s; linarith only [h₂,hs']
  have hi := abs_le.mp (show |(m:ℝ)-μ| ≤ |(m:ℝ)-μ| from le_rfl)
  have he : μ-s ≤ (m-k:ℕ) := by
    rw [Nat.cast_sub h₄]
    unfold s
    linarith only [hi.1,hk]
  have he' : ((m+k:ℕ):ℝ) ≤ μ+s := by
    rw [Nat.cast_add]
    unfold s
    linarith only [hi.2,hk]
  have hh := (local_span h (Nat.sub_le m k) hb he
    (by linarith only [he',Nat.cast_add (R:=ℝ) m k,Nat.cast_nonneg (α:=ℝ) k])).1
  have hh' := (local_span h (Nat.le_add_right m k) hb (by
    rw [Nat.cast_sub h₄] at he
    linarith only [he,Nat.cast_nonneg (α:=ℝ) k]) he').1
  rw [Nat.cast_sub h₄,sub_sub_cancel] at hh
  rw [Nat.cast_add,add_sub_cancel_left] at hh'
  refine (block_risk h.pos h.large hn _).trans (le_min ?_ ?_)
  · exact hh.trans (sub_le_self _ (hp _).1)
  · exact hh'.trans (sub_le_sub_right (hp _).2 _)

end SparseColours.Occ
