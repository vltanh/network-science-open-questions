module

public import CubicPrecision.Binary

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubicPrecision

variable {F : ℕ}

theorem Expr.nonneg (a : Expr) : 0 ≤ a.eval id := by
  induction a with
  | lit n => exact Nat.cast_nonneg _
  | scale _ ha _ ih => exact mul_nonneg ha ih
  | add _ _ i j => exact add_nonneg i j

theorem Expr.rounded (a : Expr) (F : ℕ) : 0 ≤ a.eval (chop F) := by
  cases a <;> exact nonneg_chop _ _

theorem Expr.fixed (a : Expr) (F : ℕ) : chop F (a.eval (chop F)) = a.eval (chop F) := by
  cases a with
  | lit n => exact CubicPrecision.fixed _ (Nat.cast_nonneg _)
  | scale _ ha b => exact CubicPrecision.fixed _ (mul_nonneg ha (b.rounded F))
  | add a b => exact CubicPrecision.fixed _ (add_nonneg (a.rounded F) (b.rounded F))

private theorem depthLoss {x y : ℚ} {d : ℕ} (hF : 1 ≤ F)
    (hx : 0 ≤ x) (h : (1-2/(2:ℚ)^F*d)*y ≤ x) (h' : x ≤ y) :
    (1-2/(2:ℚ)^F*↑(d+1))*y ≤ chop F x ∧ chop F x ≤ y := by
  refine ⟨?_, (below F hx).trans h'⟩
  have he := (chopping hF hx).1
  push_cast
  linarith only [he, h, mul_le_mul_of_nonneg_left h' (show (0:ℚ) ≤ 2/(2:ℚ)^F by positivity)]

private theorem extend {a : Expr} {d : ℕ} (hd : a.depth ≤ d)
    (h : (1-2/(2:ℚ)^F*a.depth)*a.eval id ≤ a.eval (chop F)) :
    (1-2/(2:ℚ)^F*d)*a.eval id ≤ a.eval (chop F) := by
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity)) _)
    a.nonneg

/-- Depth controls the loss in a positive expression, `lem:depth`. -/
theorem evaluation {F : ℕ} (hF : 1 ≤ F) (a : Expr) :
    (1 - 2 / (2:ℚ)^F * (a.depth:ℚ))*a.eval id ≤ a.eval (chop F) ∧
    a.eval (chop F) ≤ a.eval id := by
  induction a with
  | lit n => simpa [Expr.depth, Expr.eval] using
      (chopping hF (Nat.cast_nonneg (α:=ℚ) n)).imp_right And.left
  | scale c hc a ih =>
    apply depthLoss hF (mul_nonneg hc (a.rounded F)) _ (mul_le_mul_of_nonneg_left ih.2 hc)
    linarith only [mul_le_mul_of_nonneg_left ih.1 hc]
  | add a b i j =>
    apply depthLoss hF (add_nonneg (a.rounded F) (b.rounded F)) _ (add_le_add i.2 j.2)
    have ha := extend (le_max_left a.depth b.depth) i.1
    have hb := extend (le_max_right a.depth b.depth) j.1
    rw [mul_add]
    exact add_le_add ha hb

theorem lossLe {n : ℕ} (hF : 1 ≤ F) (a : Expr) (hd : a.depth ≤ 16*n) :
    (1 - 32*(n:ℚ)/2^F)*a.eval id ≤ a.eval (chop F) := by
  have h := extend hd (evaluation hF a).1
  push_cast at h
  convert h using 1
  ring

theorem fixedLt (hF : 1 ≤ F) {x a : ℚ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : chop F a = a) :
    chop F x < a ↔ x < a := by
  constructor
  · intro hlt
    by_contra! hge
    exact (not_le.mpr hlt) (h ▸ monotone_chop F ha hge)
  · exact fun hx' => (chopping hF hx).2.1.trans_lt hx'

/-- Cumulative thresholds count words by a ceiling, `lem:grid`. -/
theorem threshold {F : ℕ} {y a : ℚ} (hF : 1 ≤ F) (hy : 0 < y) (ha : 0 ≤ a)
    (hay : a ≤ y) (h : chop F a = a) :
    ticks F y a = ⌈(2:ℚ)^F * a / y⌉₊ := by
  have hq : (0:ℚ) < 2^F := by positivity
  have hceil : ⌈(2:ℚ)^F * a / y⌉₊ ≤ 2^F := by
    rw [Nat.ceil_le, div_le_iff₀ hy]
    push_cast
    exact mul_le_mul_of_nonneg_left hay hq.le
  unfold ticks
  suffices he : ((range (2^F)).filter (fun t : ℕ => chop F (y*t/2^F) < a)) =
      range ⌈(2:ℚ)^F*a/y⌉₊ by rw [he, card_range]
  ext t
  rw [mem_filter, mem_range, mem_range]
  have eq : chop F (y * t / 2^F) < a ↔ t < ⌈(2:ℚ)^F*a/y⌉₊ := by
    rw [fixedLt hF (by positivity) ha h, Nat.lt_ceil, div_lt_iff₀ hq, lt_div_iff₀ hy,
      mul_comm y, mul_comm a]
  rw [eq, and_iff_right_of_imp (fun h => h.trans_le hceil)]

end CubicPrecision
