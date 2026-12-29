module

public import SparseColours.LateCondition

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

open Real (exp)

lemma late_parameters {D Γ : ℝ} (hD : 0 ≤ D) (hΓ : 0 ≤ Γ) :
    ∃ a : ℝ, 0 < a ∧ a*Γ ≤ 1 ∧ D*a ≤ 1/4 ∧ a*Γ^2 ≤ 1 := by
  let b := 1+Γ+4*D+Γ^2
  have hb : 0 < b := by unfold b; positivity
  refine ⟨1/b,by positivity,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hb]
    unfold b
    linarith only [hD,sq_nonneg Γ]
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ hb]
    unfold b
    linarith only [hΓ,sq_nonneg Γ]
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hb]
    unfold b
    linarith only [hD,hΓ]

lemma late_scale {D Γ n z a : ℝ} (hn : 0 < n) (ha : 0 < a)
    (h₁ : a * Γ ≤ 1) (h₂ : D * a ≤ 1/4) (h₃ : a * Γ^2 ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ Γ*n) :
    let t := a * z / n
    0 ≤ t ∧ t ≤ 1 ∧ D * n * t^2 ≤ t * z/4 ∧ t * z ≤ n := by
  intro t
  have ht : 0 ≤ t := by unfold t; positivity
  have he : n*t = a*z := mul_div_cancel₀ _ hn.ne'
  refine ⟨ht,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hn
    linarith only [he,mul_le_mul_of_nonneg_left hz' ha.le,mul_le_mul_of_nonneg_right h₁ hn.le]
  · calc
      D * n * t^2 = (D*a)*(t*z) := by
        linarith only [congrArg (fun v : ℝ => v * (D*t)) he]
      _ ≤ t*z/4 := by
        linarith only [mul_le_mul_of_nonneg_right h₂ (mul_nonneg ht hz)]
  · apply le_of_mul_le_mul_left _ hn
    linarith only [congrArg (fun v : ℝ => v*z) he,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hz' 2) ha.le,
      mul_le_mul_of_nonneg_right h₃ (sq_nonneg n)]

lemma late_shift {D n z a x y m : ℝ} (hn : 0 < n) (ha : 0 < a) (hz : 0 ≤ z)
    (h : (x-y)^2 ≤ D*n) (hy : y ≤ m) :
    let t := a*z/n
    t * (x - (m+z)) ≤ a*D - 3*t*z/4 := by
  intro t
  have ht : 0 ≤ t := by unfold t; positivity
  have he : n*t = a*z := mul_div_cancel₀ _ hn.ne'
  have h₁ : z*(x-y) ≤ D*n + z^2/4 := by linarith only [sq_nonneg (x-y-z/2),h]
  apply le_of_mul_le_mul_left _ hn
  linarith only [congrArg (fun v : ℝ => v*(x-y)) he,congrArg (fun v : ℝ => v*z) he,
    mul_le_mul_of_nonneg_left h₁ ha.le,
    mul_le_mul_of_nonneg_left hy (mul_nonneg hn.le ht)]

lemma late_arithmetic {C D Γ n z a x y m : ℝ} (hn : 0 < n) (ha : 0 < a)
    (h₁ : a * Γ ≤ 1) (h₂ : C * a ≤ 1/4) (h₃ : a * Γ^2 ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ Γ*n) (h : (x-y)^2 ≤ D*n) (hy : y ≤ m) :
    let t := a*z/n
    0 ≤ t ∧ t ≤ 1 ∧ exp (C*n*t^2 + t*(x-(m+z))) + exp (-n) ≤
      (exp (a*D)+1) * exp (-(a/2) * z^2 / n) := by
  intro t
  obtain ⟨ht,ht',hc,hu⟩ := late_scale hn ha h₁ h₂ h₃ hz hz'
  have he : -(a/2) * z^2 / n = -(t*z/2) := by unfold t; ring
  refine ⟨ht,ht',?_⟩
  rw [add_mul,one_mul,← Real.exp_add,he]
  exact add_le_add (Real.exp_monotone (by
      linarith only [hc,late_shift hn ha hz h hy]))
    (Real.exp_monotone (by linarith only [hu,hn]))



theorem late_simple (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R Γ : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      let H : Fresh V ((Fintype.card V).choose 2) → ℝ :=
        fun ω => total (feasible q r) 0 ω.val
      ∀ z : ℝ, 0 ≤ z → z ≤ Γ * (Fintype.card V : ℝ) →
        avg (fun ω => if avg H + z ≤ H ω then 1 else 0) ≤
          C * Real.exp (-c * z^2 / Fintype.card V) := by
  let B := horizon q R
  obtain ⟨C,hC,h⟩ := late_independent B
  obtain ⟨K,hK,hv⟩ := capped_variance B
  obtain ⟨a,ha,h₁,h₂,h₃⟩ := late_parameters (by positivity : 0 ≤ C*B) (Nat.cast_nonneg Γ)
  have hp : 0 < penalty B := Real.exp_pos _
  let D := penalty B * K * B
  refine ⟨penalty B * (exp (a*D)+1),a/2,by positivity,by positivity,?_⟩
  intro V _ hn r hr H z hz hz'
  let L := min (B * Fintype.card V) (lengthAll V)
  have hl : L ≤ B * Fintype.card V := min_le_left _ _
  have hL : L ≤ lengthAll V := min_le_right _ _
  have hl' : (L:ℝ) ≤ B * (Fintype.card V:ℝ) := by exact_mod_cast hl
  have hn' : 0 < (Fintype.card V:ℝ) := by exact_mod_cast show 0 < Fintype.card V by omega
  let f := fun ω : Fin L → Pair V => total (feasible q r) 0 ω
  have he : (avg f - simpleMean V q r L)^2 ≤ D * Fintype.card V := by
    refine (compare_mean q r hn hl hL).trans ?_
    refine (mul_le_mul_of_nonneg_left (hv hn q hq r _ hl) hp.le).trans ?_
    unfold D
    linarith only [mul_le_mul_of_nonneg_left hl' (mul_nonneg hp.le hK.le)]
  obtain ⟨ht,ht',hu⟩ := late_arithmetic hn' ha h₁ h₂ h₃ hz hz' he (mean_le_full q r hL)
  rw [mul_assoc (penalty B)]
  refine (fresh_event q r hn hl hL (avg H + z)).trans (mul_le_mul_of_nonneg_left
    ((add_le_add ?_ (overrun_bound q r hq hr (show L = _ from rfl))).trans hu) hp.le)
  refine (markov_late ht (h hn q hq r L hl _ ht ht') (avg H+z)).trans ?_
  apply Real.exp_monotone
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) le_rfl
  linarith only [mul_le_mul_of_nonneg_left hl' hC.le]

end SparseColours.Occ
