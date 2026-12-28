module

public import FiniteCheeger.Transfer

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteCheeger

/-- A parameter choice for every rational conductance strictly below one half, `lem:parameters`. -/
theorem hubParameters {d x A L : ℝ} (hd : 1 ≤ d) (hx : 0 < x)
    (hg : 2*x + 1 ≤ d) (ha : 1 ≤ A) (hl : (8*d)^2 * d * A < L) :
    let t := 8*d
    let D := t*L
    let C := 2*t^2*x*A
    let W := 2*D*d*A
    W ≤ 2 * (1/t) * L^2 ∧
    (t-1)*(L-1) ≤ D-C ∧ D-C ≤ L^2-1 ∧
    D*x/d + C ≤ (t-2)*L * (1/2-1/t) := by
  let t := 8*d
  have ht : 8 ≤ t := by unfold t; linarith
  have htp : 0 < t := by linarith
  have hA : 0 < A := by linarith
  have hB : 1 ≤ d*A := one_le_mul_of_one_le_of_one_le hd ha
  have hm : t^2 ≤ t^2*d*A := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right (sq_nonneg t) hB
  have hL : t + 1 ≤ L := by
    have h1 : t^2 < L := hm.trans_lt hl
    nlinarith
  have hLp : 0 < L := by linarith
  have hc : 2*t^2*x*A ≤ L := by
    have h := mul_le_mul_of_nonneg_left (show 2*x ≤ d by linarith)
      (show 0 ≤ t^2*A by positivity)
    change t^2*d*A < L at hl
    linarith
  dsimp only
  change 2*(t*L)*d*A ≤ 2*(1/t)*L^2 ∧ (t-1)*(L-1) ≤ t*L-2*t^2*x*A ∧
    t*L-2*t^2*x*A ≤ L^2-1 ∧ t*L*x/d+2*t^2*x*A ≤ (t-2)*L*(1/2-1/t)
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    exact le_of_lt hl
  · linarith
  · nlinarith [show 0 ≤ 2*t^2*x*A by positivity]
  · have hd' : 0 < d := by linarith
    have he : t*L*x/d = 8*x*L := by unfold t; field_simp
    have hh : (t/2-2)*L ≤ (t-2)*L*(1/2-1/t) := by
      field_simp
      linarith
    rw [he]
    apply le_trans _ hh
    have h1 := mul_le_mul_of_nonneg_right (show 8*x + 4 ≤ t/2 by unfold t; linarith) hLp.le
    linarith

/-- Layer masses and normalized flows with their common scale, `lem:realization`. -/
theorem realization {a b : ℝ} (hb : 0 < b) (h : b < a) (D : ℝ) (N : ℕ) :
    let r := Real.sqrt (b/a)
    let d := a+b
    let x := a-b
    let Z := D*d*x*b^N
    0 < r ∧ r < 1 ∧ drift r = x/d ∧
    Z * first r = D*d*a*b^N ∧ Z * edge r 0 = D*d*a*b^N*(x/d) ∧
    ∀ i ≤ N, Z * scale r i = D*d*x*a^i*b^(N-i) ∧
      Z * edge r i = D*d*x*a^i*b^(N-i)*(a/d) := by
  have ha := hb.trans h
  have hx : 0 < a-b := sub_pos.mpr h
  let r := Real.sqrt (b/a)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hb ha)
  have hu : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by
    rw [one_pow,div_lt_iff₀ ha,one_mul]
    exact h)
  have hr2 : r^2 = b/a := Real.sq_sqrt (div_pos hb ha).le
  have hd : drift r = (a-b)/(a+b) := by
    rw [drift,hr2]
    field_simp
  have hf : forward r = a/(a+b) := by
    rw [forward,hr2]
    field_simp
  have hm : first r = a/(a-b) := by
    rw [first,hr2]
    field_simp
  dsimp only
  refine ⟨hr,hu,hd,?_,?_,?_⟩
  · rw [hm]
    field_simp
  · rw [edge,hf]
    simp only [scale,pow_zero]
    field_simp
  intro i hi
  have hs : D*(a+b)*(a-b)*b^N * scale r i = D*(a+b)*(a-b)*a^i*b^(N-i) := by
    rw [scale,← pow_mul, Nat.mul_comm i 2, pow_mul,hr2,div_pow,
      show b^N = b^(N-i)*b^i by rw [← pow_add,Nat.sub_add_cancel hi]]
    field_simp
  refine ⟨hs,?_⟩
  rw [edge,hf,← hs]
  ring

end FiniteCheeger
