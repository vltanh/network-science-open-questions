module

public import HalfLoop.Rigidity
public import HalfLoop.Realization

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HalfLoop

/-- The cubic turn matrix expands the squared norm by the squared coordinate sum. See `lem:norm`. -/
theorem cubicNorm (x y z : ℂ) :
    ‖y+z‖^2 + ‖x+z‖^2 + ‖x+y‖^2 =
    ‖x‖^2 + ‖y‖^2 + ‖z‖^2 + ‖x+y+z‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

/-- A strict diagonal contraction cannot equal the cubic turn operator on a nonzero vector. See `lem:root`. -/
theorem rootTest (x y z u v w : ℂ) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hw : ‖w‖ < 1)
    (hx : u*x = y+z) (hy : v*y = x+z) (hz : w*z = x+y) : False := by
  have hs (a b : ℂ) (ha : ‖a‖ < 1) :
      ‖a*b‖^2 ≤ ‖b‖^2 ∧ (b ≠ 0 → ‖a*b‖^2 < ‖b‖^2) := by
    rw [norm_mul]
    constructor
    · gcongr
      simpa using mul_le_mul_of_nonneg_right ha.le (norm_nonneg b)
    · intro hb
      have h' : ‖a‖ * ‖b‖ < ‖b‖ := by
        simpa using (mul_lt_mul_of_pos_right ha (norm_pos_iff.mpr hb))
      gcongr
  have h := cubicNorm x y z
  rw [← hx, ← hy, ← hz] at h
  obtain ⟨ha,ha'⟩ := hs u x hu
  obtain ⟨hb,hb'⟩ := hs v y hv
  obtain ⟨hc,hc'⟩ := hs w z hw
  have hd := sq_nonneg ‖w*z+z‖
  rcases hne with hn|hn|hn
  · linarith only [h,ha' hn,hb,hc,hd]
  · linarith only [h,ha,hb' hn,hc,hd]
  · linarith only [h,ha,hb,hc' hn,hd]

/-- Turn the entropy product estimate into an integer bound. See `lem:powers`. -/
theorem powers (L n w e b : ℕ) (hn : L+5 ≤ n) (he : 2*e < b*(2*n-1))
    (hw : w^(2*n-1) ≤ 3^(2*e)) : w < 3^b := by
  have _ : 0 < 2*n-1 := by omega
  by_contra! h
  have hx := Nat.pow_le_pow_left h (2*n-1)
  rw [← pow_mul] at hx
  have hlt : 3^(2*e) < (3:ℕ)^(b*(2*n-1)) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).2 he
  exact (not_lt_of_ge (hx.trans hw)) hlt

/-- Bound the entropy exponents of detached and attached components. See `lem:sizes`. -/
theorem sizes (L n m : ℕ) (hn : L+5 ≤ n) (hm : m = 2*n+1) :
    2*(m+L) < 3*(2*n-1) ∧ 2*(2*m+L) < 5*(2*n-1) ∧
    2*(m+L) ≤ 4*n+2*L+2 := by
  omega

/-- Two blocks at the same critical point must have equal value. See `lem:passage`. -/
theorem passage (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 1 - a*b - a*x - b*x - 2*a*b*x = 0)
    (hy : 1 - a*b - a*y - b*y - 2*a*b*y = 0) : x = y := by
  have h : (a+b+2*a*b)*(x-y) = 0 := by
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))

/-- The exponents force the stem, the arms and the cost. See `thm:forced`. -/
theorem forced (a b c d T L p m e : ℕ)
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Odd d)
    (hl : Even L) (ht : T + L = 2*p)
    (hm : a+b+2 = 2*m) (he : 2*e = 2*p+c+d+2)
    (h : ([c,d,T] : List ℕ).Perm [a,b,L]) :
    T = L ∧ p = L ∧ e = m + L ∧ (c = a ∧ d = b ∨ c = b ∧ d = a) := by
  have hT : T = a ∨ T = b ∨ T = L := by
    simpa using h.mem_iff.mp (show T ∈ [c,d,T] by simp)
  have hC : c = a ∨ c = b ∨ c = L := by
    simpa using h.mem_iff.mp (show c ∈ [c,d,T] by simp)
  have hsum := h.sum_eq
  simp only [List.sum_cons, List.sum_nil] at hsum
  obtain ⟨a',ha⟩ := ha
  obtain ⟨b',hb⟩ := hb
  obtain ⟨c',hc⟩ := hc
  obtain ⟨d',hd⟩ := hd
  obtain ⟨l,hl⟩ := hl
  omega

end HalfLoop
