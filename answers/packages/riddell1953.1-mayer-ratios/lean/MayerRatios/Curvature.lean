module

public import MayerRatios.Marked
public import MayerRatios.Initial
public import MayerRatios.Graft

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

private theorem choose_center {a b c w s e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a ≤ c) (hw : 0 ≤ w) (he : 0 ≤ e)
    (h : ∀ r : ℝ, 0 ≤ r → 2*r*(w*b) ≤ (r^2+e)*a + s*c) :
    w^2*b^2 ≤ (s+e)*a*c := by
  have hi := h (w*b/a) (by positivity)
  have hh : (w*b/a)*a = w*b := div_mul_cancel₀ _ ha.ne'
  have hh' : (w*b/a)^2*a = (w*b/a)*(w*b) := by rw [sq,mul_assoc,hh]
  rw [add_mul,hh'] at hi
  have hj : w*b/a*(w*b) ≤ (s+e)*c := by
    linarith only [hi,mul_le_mul_of_nonneg_left hc he]
  have hm := mul_le_mul_of_nonneg_right hj ha.le
  rw [mul_right_comm (w*b/a),hh] at hm
  linarith only [hm]

private theorem numeric_bound (m : ℝ) (hm : 20000 ≤ m) :
    (1+2/(1/400*m))^2 + 3*m/(1/400*m)^2 ≤
      (1-1/m)^2*(1+482000/m) := by
  have hp : 0 < m := by linarith
  field_simp
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hm)]

/-- Quantitative curvature with explicit absolute constants. -/
theorem curvature_bound {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) (n : ℕ)
    (hn : 20000 ≤ n) :
    (rooted f (n+1))^2 ≤ (1+482000/(n+1:ℝ)) * rooted f n * rooted f (n+2) := by
  obtain ⟨h₀,h₁,h₂⟩ := initialGrowth hd hf
  have join := (treeBounds hf).1
  have hp (i : ℕ) : 0 < rooted f i :=
    (show (0:ℝ) < (9/8)^(i/2) by positivity).trans_le (Rare.base_power h₂ h₀ h₁ join i)
  have h₂' : rooted f n ≤ rooted f (n+2) :=
    (le_mul_of_one_le_right (hp n).le (show 1 ≤ rooted f 2 by linarith)).trans (join n 2)
  let m := (n+1:ℝ)
  have hm : 20000 ≤ m := by unfold m; exact_mod_cast (show 20000 ≤ n+1 by omega)
  have hmp : 1 < m := by linarith
  have hw : 0 < 1-1/m := sub_pos.mpr ((div_lt_one (by linarith)).mpr hmp)
  let b := 1/400*m
  have hb : 0 < b := mul_pos (by norm_num) (by linarith)
  have eq : Fintype.card (Option (Fin n)) = n+1 := by simp
  have hr : (Fintype.card (Option (Fin n)) : ℝ) *
      (∑ t : Tree (Option (Fin n)), if (#t.leaves:ℝ) < b then t.integralWeight f else 0) ≤
        ∑ t : Tree (Option (Fin n)), t.integralWeight f := by
    rw [Tree.sum_integral hf,eq]
    have hr' := Rare.rare_bound hf eq (by omega)
    push_cast at hr' ⊢
    exact hr'.trans (mul_le_mul_of_nonneg_left (Rare.base_power h₂ h₀ h₁ join _)
      (by positivity))
  have h := choose_center (hp n) (hp (n+1)) h₂' hw.le
    (show 0 ≤ 3*m/b^2 by unfold m; positivity)
    (Tree.centered hf (Fintype.card_fin n) hb hr)
  apply le_of_mul_le_mul_left _ (pow_pos hw 2)
  refine h.trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (numeric_bound m hm) (hp n).le) (hp _).le

/-- The downward curvature of log coefficients is uniformly bounded at scale 1/n. -/
theorem curvature :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      (rooted f (n+1))^2 ≤ Real.exp (A / (n+1:ℝ)) * rooted f n * rooted f (n+2) := by
  refine ⟨482000,by norm_num,20000,?_⟩
  intro d hd f hf n hn
  have h (i : ℕ) : 0 ≤ rooted f i := by
    rw [rooted,tsum_fintype]
    exact div_nonneg (sum_nonneg fun t _ => (t.integral_range hf).1) (Nat.cast_nonneg _)
  refine (curvature_bound hd hf n hn).trans ?_
  apply mul_le_mul_of_nonneg_right _ (h _)
  apply mul_le_mul_of_nonneg_right _ (h _)
  rw [add_comm]
  exact Real.add_one_le_exp _

end
end MayerRatios
