module

public import FiniteCheeger.Tangent

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteCheeger

private theorem curved {V E : Type} [Fintype V] [Fintype E] {G : Network V E}
    {h b : ℝ} (hex : G.expands h) (hb : G.budget b) (hh : 0 ≤ h) (hu : h < 1)
    (hcase : b = 1 ∨ (b = 1/2 ∧ h ≤ 4/5)) (f : V → ℝ) :
    arc h * G.vol (fun x => (f x)^2) ≤ G.energy f := by
  let s := Real.sqrt (1-h^2)
  have hp : 0 < 1 - h^2 := by nlinarith
  have hs : 0 < s := Real.sqrt_pos.2 hp
  have hs2 : s^2 = 1-h^2 := Real.sq_sqrt hp.le
  have ht : 0 ≤ h / s := div_nonneg hh hs.le
  have hc : 0 ≤ 1/s - 1 := sub_nonneg.mpr ((le_div_iff₀ hs).mpr (by nlinarith [sq_nonneg h]))
  have he : (1+(1/s-1))^2 = 1+(h/s)^2 := by
    rw [add_sub_cancel]
    field_simp
    linarith
  have hk : h/s ≤ 1 + b*(1/s-1) := by
    rw [div_le_iff₀ hs]
    have eq : (1+b*(1/s-1))*s = s + b*(1-s) := by field_simp
    rw [eq]
    rcases hcase with rfl|⟨rfl,hi⟩
    · linarith
    have hu' : 3/5 ≤ s := by nlinarith
    linarith
  have eq : h/s*h-(1/s-1) = arc h := by
    change _ = 1 - s
    field_simp
    linarith
  rw [← eq]
  exact tangent hex hb ht hc he hk f

/-- The sharp lower envelope with half of the killing charged, `thm:half`. -/
theorem envelope {V E : Type} [Fintype V] [Fintype E] {G : Network V E} {h : ℝ}
    (hex : G.expands h) (hb : G.budget (1/2)) (hh : 0 ≤ h) (f : V → ℝ) :
    lower h * G.vol (fun x => (f x)^2) ≤ G.energy f := by
  unfold lower
  split
  next h => exact curved hex hb hh (by linarith) (Or.inr ⟨rfl,h⟩) f
  have h1 := tangent (t:=4/3) (c:=2/3) hex hb (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) f
  linarith only [h1]

/-- The curved lower bound for the full rate budget, `thm:full`. -/
theorem fullBudget {V E : Type} [Fintype V] [Fintype E] {G : Network V E} {h : ℝ}
    (hex : G.expands h) (hb : G.budget 1) (hh : 0 ≤ h) (hu : h < 1) (f : V → ℝ) :
    arc h * G.vol (fun x => (f x)^2) ≤ G.energy f := by
  exact curved hex hb hh hu (Or.inl rfl) f

/-- Exact equality on the upper part of the linear branch, `thm:pair`. -/
theorem pairEquality {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    (∀ x y : ℝ, (2-a)*(x+3*y) ≤ a*|x-y| + (2-2*a)*x + (6-2*a)*y) ∧
    (∀ x y : ℝ, a*(x-y)^2 + (2-2*a)*x^2 + (6-2*a)*y^2 =
      lower (2-a)*(x^2+3*y^2) + a/3*(x-3*y)^2) := by
  constructor
  · intro x y
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self (x-y)) ha]
  intro x y
  rw [lower,ite_eq_right (by linarith : ¬ 2-a ≤ 4/5)]
  ring

end FiniteCheeger
