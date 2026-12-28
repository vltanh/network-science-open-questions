module

public import CubicPrecision.Evaluation
public import CubicPrecision.Fractions

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubicPrecision

variable {F n : ℕ}

private theorem exact_growth (l : List Expr) (a : Expr) :
    a.eval id ≤ (l.foldl Expr.add a).eval id ∧
    a.depth ≤ (l.foldl Expr.add a).depth := by
  induction l generalizing a with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons b l ih =>
    have h := ih (.add a b)
    exact ⟨(le_add_of_nonneg_right b.nonneg).trans h.1,
      (le_max_left _ _).trans ((Nat.le_succ _).trans h.2)⟩

private theorem rounded_growth (F : ℕ) (a b : Expr) :
    a.eval (chop F) ≤ (Expr.add a b).eval (chop F) := by
  have h := monotone_chop F (a.rounded F) (le_add_of_nonneg_right (b.rounded F))
  rw [a.fixed] at h
  exact h

private theorem rounded_tail (F : ℕ) (l : List Expr) (a : Expr) :
    a.eval (chop F) ≤ (l.foldl Expr.add a).eval (chop F) := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih => exact (rounded_growth F a b).trans (ih _)

theorem term_le (d : Draw) : d.item.eval id ≤ d.total.eval id :=
  (le_add_of_nonneg_left d.left.nonneg).trans (exact_growth d.rest d.right).1

theorem term_depth (d : Draw) : d.item.depth ≤ d.total.depth :=
  (le_max_right _ _).trans ((Nat.le_succ _).trans (exact_growth d.rest d.right).2)

/-- A zero term owns no words, `lem:empty`. -/
theorem emptyTerm {F : ℕ} (hF : 1 ≤ F) (d : Draw) (h : d.item.eval id = 0) :
    d.sample F = 0 := by
  have hm := (evaluation hF d.item).2
  rw [h] at hm
  have hz := hm.antisymm (d.item.rounded F)
  have he : d.right.eval (chop F) = d.left.eval (chop F) := by
    simp only [Draw.right, Expr.eval, hz, add_zero, Expr.fixed]
  simp [Draw.sample, he]

theorem positive_mass {d : Draw} (hd : d.admits n) : 0 < d.item.eval id := by
  rcases hd.2 with ⟨hx,_⟩|⟨_,_,_,_,_,hk,hx,_,he,_⟩
  · exact hx.symm ▸ (show (0:ℚ) < 1 by norm_num)
  · rw [he]; exact mul_pos hk hx

theorem scaled {d : Draw} (hn : 4 ≤ n) (hd : d.admits n) :
    d.total.eval id ≤ 48 * (n:ℚ)^3 * d.item.eval id := by
  rcases hd.2 with ⟨hx,hy⟩|⟨i,hi,k,x,y,hk,hx,hp,he,hg⟩
  · have hm : (1:ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h3 : (n:ℚ) ≤ (n:ℚ)^3 := by
      simpa using pow_le_pow_right₀ hm (show 1 ≤ 3 by decide)
    rw [hx]
    linarith
  rw [he,hg]
  calc
    _ ≤ k * (48*(4+2*(i:ℚ))^3*x) := mul_le_mul_of_nonneg_left (fraction hp hx) hk.le
    _ = 48*(4+2*(i:ℚ))^3*(k*x) := by ring
    _ ≤ _ := by gcongr; exact_mod_cast hi

private theorem weightInterval (hF : 1 ≤ F) (d : Draw) :
    let m := d.right.eval (chop F) - d.left.eval (chop F)
    d.item.eval (chop F) - 2/(2:ℚ)^F*d.total.eval id ≤ m ∧ m ≤ d.item.eval id := by
  have hp := add_nonneg (d.left.rounded F) (d.item.rounded F)
  have hi := (evaluation hF d.item).2
  have hs : d.left.eval (chop F) + d.item.eval (chop F) ≤ d.total.eval id :=
    (add_le_add (evaluation hF d.left).2 hi).trans (exact_growth d.rest d.right).1
  have ht := mul_le_mul_of_nonneg_left hs (show (0:ℚ) ≤ 2/(2:ℚ)^F by positivity)
  simp only [Draw.right, Expr.eval]
  exact ⟨by linarith only [ht,(chopping hF hp).1], by linarith only [hi, below F hp]⟩

private theorem grid {a y : ℚ} (hF : 1 ≤ F) (hy : 0 < y) (ha : 0 ≤ a)
    (hay : a ≤ y) (h : chop F a = a) :
    a ≤ (ticks F y a : ℚ) / 2^F * y ∧ (ticks F y a : ℚ) / 2^F * y ≤ a + y / 2^F := by
  rw [threshold hF hy ha hay h]
  have hq : (0:ℚ) < 2^F := by positivity
  have hl := (div_le_iff₀ hy).mp (Nat.le_ceil ((2:ℚ)^F*a/y))
  have hh := (lt_div_iff₀ hy).mp (show (↑⌈(2:ℚ)^F*a/y⌉₊ : ℚ)-1 < 2^F*a/y by
    linarith only [Nat.ceil_lt_add_one (show (0:ℚ) ≤ 2^F*a/y by positivity)])
  rw [div_mul_eq_mul_div, le_div_iff₀ hq, add_div' _ _ _ hq.ne', div_le_div_iff_of_pos_right hq]
  constructor <;> linarith

private theorem sampling (hF : 1 ≤ F) (d : Draw) (hd : d.total.depth ≤ 16*n)
    (hy : 0 < d.total.eval (chop F)) :
    let y := d.total.eval (chop F)
    (1-32*(n:ℚ)/(2:ℚ)^F)*d.item.eval id - 3/(2:ℚ)^F*d.total.eval id ≤ d.sample F * y ∧
      d.sample F * y ≤ d.item.eval id + 1/(2:ℚ)^F*d.total.eval id := by
  have hHi := rounded_tail F d.rest d.right
  have hLo := (rounded_growth F d.left d.item).trans hHi
  have hl := grid hF hy (d.left.rounded F) hLo (d.left.fixed F)
  have hh := grid hF hy (d.right.rounded F) hHi (d.right.fixed F)
  have hw := weightInterval hF d
  have hq : (0:ℚ) < 2^F := by positivity
  have he := div_le_div_of_nonneg_right (evaluation hF d.total).2 hq.le
  have h := lossLe hF d.item ((term_depth d).trans hd)
  dsimp only [Draw.sample]
  rw [sub_div, sub_mul]
  have h1 : (1:ℚ)/(2:ℚ)^F*d.total.eval id = d.total.eval id / 2^F := by ring
  have h2 : (3:ℚ)/(2:ℚ)^F*d.total.eval id =
      2/(2:ℚ)^F*d.total.eval id + d.total.eval id / 2^F := by ring
  rw [h1, h2]
  constructor
  · linarith only [hl.2,hh.1,he,hw.1,h]
  · linarith only [hl.1,hh.2,he,hw.2]

theorem powers {m q : ℚ} (hm : 4 ≤ m) (hq : 1024*m^4 ≤ q) :
    160*m^3/q ≤ 1 ∧ 32*m/q ≤ 2*m^3/q ∧ 32*m/q < 1 := by
  have hp : 0 < m := by linarith
  have h3 : 0 < m^3 := by positivity
  have h4 : 4*m^3 ≤ m^4 := by
    linarith only [mul_le_mul_of_nonneg_right hm h3.le]
  have hq0 : 0 < q := by linarith
  have hs : 16*m ≤ m^3 := by
    have h2 : 16 ≤ m^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h2 hp.le]
  rw [div_le_iff₀ hq0, div_le_div_iff_of_pos_right hq0, div_lt_iff₀ hq0]
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem ratio {m q x z y r : ℚ} (hm : 4 ≤ m) (hq : 1024*m^4 ≤ q)
    (hx : 0 < x) (hz : 0 < z) (h : z ≤ 48 * m^3 * x) (hy : 0 < y) (hyz : y ≤ z)
    (hy' : (1-32*m/q)*z ≤ y)
    (hl : (1-32*m/q)*x - 3/q*z ≤ r*y) (hr : r*y ≤ x + 1/q*z) :
    (1-160*m^3/q)*(x/z) ≤ r ∧ r ≤ (1+160*m^3/q)*(x/z) := by
  obtain ⟨hδ, hm', h1⟩ := powers hm hq
  let t := m^3/q
  let f := 32*m/q
  have hp : 0 < m := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have ht : 0 ≤ t := by unfold t; positivity
  have hd : 160*t ≤ 1 := by unfold t; rw [← mul_div_assoc]; exact hδ
  have hf : f ≤ 2*t := by unfold t; rw [← mul_div_assoc]; exact hm'
  have hf0 : 0 ≤ f := by unfold f; positivity
  have hcut : (1:ℚ)/q*z ≤ 48*t*x := by
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1:ℚ)/q)).trans ?_
    unfold t; exact le_of_eq (by ring)
  have hcut' : (3:ℚ)/q*z ≤ 144*t*x := by
    rw [show (3:ℚ)/q = 3*(1/q) by ring]
    linarith only [hcut]
  have htx := mul_nonneg ht hx.le
  have hfx := mul_le_mul_of_nonneg_right hf hx.le
  have hlow : (1-160*t)*x ≤ r*y := by
    change (1-f)*x - 3/q*z ≤ r*y at hl
    linarith only [hl,hcut',htx,hfx]
  have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_left
    ((mul_nonneg (sub_nonneg.mpr hd) hx.le).trans hlow) hy
  rw [← mul_div_assoc _ x z, ← mul_div_assoc _ x z, div_le_iff₀ hz, le_div_iff₀ hz,
    mul_div_assoc (160:ℚ)]
  change (1-160*t)*x ≤ r*z ∧ r*z ≤ (1+160*t)*x
  refine ⟨hlow.trans (mul_le_mul_of_nonneg_left hyz hr0), ?_⟩
  have hhigh : r*((1-f)*z) ≤ x+48*t*x :=
    (mul_le_mul_of_nonneg_left hy' hr0).trans (hr.trans (add_le_add le_rfl hcut))
  have hcross := mul_le_mul_of_nonneg_right hd (mul_nonneg hf0 hx.le)
  apply le_of_mul_le_mul_left _ (show 0 < 1-f from sub_pos.mpr h1)
  linarith only [hhigh,hcross,hfx,htx]

/-- Relative error of any admissible positive choice, `lem:local`. -/
theorem localError {F n : ℕ} (hn : 4 ≤ n) (hF : 1024*(n:ℚ)^4 ≤ 2^F)
    {d : Draw} (hd : d.admits n) :
    let δ := 160*(n:ℚ)^3 / 2^F
    (1-δ)*d.prob ≤ d.sample F ∧ d.sample F ≤ (1+δ)*d.prob := by
  have hm : (4:ℚ) ≤ n := by exact_mod_cast hn
  have hbits : 1 ≤ F := by
    by_contra! he
    have he0 : F = 0 := by omega
    rw [he0, pow_zero] at hF
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 4) hm 4
    linarith
  have hx := positive_mass hd
  have hz := hx.trans_le (term_le d)
  have hy := lossLe hbits d.total hd.1
  have hp := lt_of_lt_of_le (mul_pos (sub_pos.mpr (powers hm hF).2.2) hz) hy
  have ht := sampling hbits d hd.1 hp
  exact ratio hm hF hx hz (scaled hn hd) hp (evaluation hbits d.total).2 hy ht.1 ht.2

end CubicPrecision
