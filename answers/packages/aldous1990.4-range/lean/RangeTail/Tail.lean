module

public import RangeTail.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RangeTail

variable {V : Type} [Fintype V]

open Real

private lemma chord (t d z : ℝ) (hd : 0 < d) (hz : |z| ≤ d) :
    exp (t * z) ≤ exp ((t * d)^2 / 2) + sinh (t*d) / d * z := by
  obtain ⟨h1,h2⟩ := abs_le.mp hz
  let a := (d+z)/(2*d)
  let b := (d-z)/(2*d)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hab : a + b = 1 := by dsimp [a,b]; field_simp; ring
  have h := convexOn_exp.2 (Set.mem_univ (t*d)) (Set.mem_univ (-(t*d))) ha hb hab
  simp only [smul_eq_mul] at h
  rw [show a*(t*d)+b* -(t*d) = t*z by dsimp [a,b]; field_simp; ring,
    ← cosh_add_sinh (t*d), ← cosh_sub_sinh (t*d)] at h
  refine h.trans ?_
  calc
    _ = cosh (t*d) + sinh (t*d) / d * z := by dsimp [a,b]; field_simp; ring
    _ ≤ _ := add_le_add_left (cosh_le_exp_half_sq _) _

private lemma tilt {Ω : Type} [Fintype Ω] (μ w z : Ω → ℝ) (t d : ℝ)
    (ht : 0 ≤ t) (hd : 0 < d) (hn : ∀ u, 0 ≤ μ u) (hw : ∀ u, 0 ≤ w u)
    (hb : ∀ u, |z u| ≤ d) (hc : ∑ u, μ u * w u * z u ≤ 0) :
    ∑ u, μ u * w u * exp (t * z u) ≤
      (∑ u, μ u * w u) * exp ((t*d)^2 / 2) := by
  have hs : 0 ≤ sinh (t*d) := by
    have h := exp_le_exp.mpr (show -(t*d) ≤ t*d by nlinarith)
    rw [← cosh_add_sinh (t*d), ← cosh_sub_sinh (t*d)] at h
    linarith
  calc
    _ ≤ ∑ u, (μ u * w u * exp ((t*d)^2 / 2) +
        sinh (t*d) / d * (μ u * w u * z u)) := by
      apply sum_le_sum
      intro u _
      refine (mul_le_mul_of_nonneg_left (chord t d (z u) hd (hb u))
        (mul_nonneg (hn u) (hw u))).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hs hd.le) hc)

/-- A finite bounded-increment supermartingale has a Gaussian upper tail. See `lem:tail`. -/
theorem concentration {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (X : ℕ → Ω → ℝ)
    (m : ℕ) (d x : ℝ) (hm : 0 < m) (hd : 0 < d) (hx : 0 ≤ x)
    (hn : ∀ ω, 0 ≤ μ ω) (ht : ∑ ω, μ ω = 1) (hb : ∀ i < m, ∀ ω, |X i ω| ≤ d)
    (hc : ∀ i < m, ∀ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) →
      (∀ u v, (∀ j < i, X j u = X j v) → w u = w v) →
      ∑ ω, μ ω * w ω * X i ω ≤ 0) :
    (∑ ω ∈ univ.filter (fun ω => x ≤ ∑ i ∈ range m, X i ω), μ ω) ≤
      Real.exp (-(x ^ 2) / (2 * m * d ^ 2)) := by
  let t := x / (m * d^2)
  have ht0 : 0 ≤ t := by unfold t; positivity
  let w (i : ℕ) (ω : Ω) := exp (t * ∑ j ∈ range i, X j ω)
  have hw (i : ℕ) (ω : Ω) : 0 ≤ w i ω := (exp_pos _).le
  have mgf (i : ℕ) (hi : i ≤ m) :
      ∑ ω, μ ω * w i ω ≤ exp (i * ((t*d)^2 / 2)) := by
    induction i with
    | zero => simp [w, ht]
    | succ i ih =>
      have h : ∑ ω, μ ω * w i ω * X i ω ≤ 0 := by
        apply hc i hi (w i) (hw i)
        intro u v h
        unfold w
        rw [sum_congr rfl (show ∀ j ∈ range i, X j u = X j v from
          fun j hj => h j (mem_range.mp hj))]
      calc
        _ = ∑ ω, μ ω * w i ω * exp (t * X i ω) := by
          apply sum_congr rfl
          intro ω _
          simp [w, sum_range_succ, mul_add, exp_add, mul_assoc]
        _ ≤ _ := by
          refine (tilt _ _ _ t d ht0 hd hn (hw i) (hb i hi) h).trans ?_
          rw [Nat.cast_succ, add_mul, one_mul, exp_add]
          exact mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hi)) (exp_pos _).le
  have h : (∑ ω ∈ univ.filter (fun ω => x ≤ ∑ i ∈ range m, X i ω), μ ω)
      * exp (t*x) ≤ exp (m * ((t*d)^2 / 2)) := by
    rw [sum_mul, sum_filter]
    refine le_trans (sum_le_sum ?_) (mgf m le_rfl)
    intro ω _
    split
    · rename_i hh
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh ht0)) (hn ω)
    · exact mul_nonneg (hn ω) (hw m ω)
  apply (le_div_iff₀ (exp_pos (t*x))).mpr h |>.trans_eq
  rw [← exp_sub]
  congr 1
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  dsimp [t]
  field_simp
  ring

end RangeTail
