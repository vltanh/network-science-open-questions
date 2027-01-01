module

public import ReceiverTest.CubicResample

@[expose] public section

namespace ReceiverTest.Cubic

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

noncomputable section

variable {E S : Type} [Fintype E] [Fintype S]

open Function

omit [Fintype E] [Fintype S] in
lemma eq_of_omits {f : (E → S) → ℝ} (hf : ∀ e, Omits e f) (s : Finset E)
    (x y : E → S) (h : ∀ e ∉ s, x e = y e) : f x = f y := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have hx : x = y := funext (fun e => h e (notMem_empty _))
    rw [hx]
  | @insert e s he ih =>
    rw [← hf e x (y e)]
    apply ih
    intro i hi
    by_cases hie : i = e
    · subst i
      exact update_self _ _ _
    rw [update_of_ne hie]
    exact h i (fun hin => (mem_insert.mp hin).elim hie hi)

namespace Law

variable (L : Law E S)

lemma avg_sq_constant {f : (E → S) → ℝ} (hf : ∀ e, Omits e f) :
    avg L.mass (fun x => f x ^ 2) = avg L.mass f ^ 2 := by
  have h (x) : f x = avg L.mass f := by
    rw [← avg_const L.mass_total (f x)]
    exact avg_congr (fun y => eq_of_omits hf univ x y (fun i hi => (hi (mem_univ i)).elim))
  exact Eq.trans (avg_congr (fun x => congrArg (· ^ 2) (h x))) (avg_const L.mass_total _)

/-- The coordinate average preserves the mean and contracts every residual in the other
coordinates. Induction removes the coordinates one at a time. -/
lemma variance_over (A : Finset E) (f : (E → S) → ℝ) (g : E → (E → S) → ℝ)
    (hf : ∀ e ∉ A, Omits e f) (hg : ∀ e, Omits e (g e)) :
    avg L.mass (fun x => f x ^ 2) ≤ (avg L.mass f)^2 +
      ∑ e ∈ A, avg L.mass (fun x => (f x - g e x)^2) := by
  induction A using Finset.induction_on generalizing f g with
  | empty =>
    rw [sum_empty,add_zero]
    exact (L.avg_sq_constant (fun e => hf e (notMem_empty _))).le
  | @insert e A he ih =>
    have h₁ (i) (hi : i ∉ A) : Omits i (L.sweep e f) := by
      by_cases hie : i = e
      · subst i
        exact L.sweep_omits _ _
      exact L.sweep_preserves _ (hf _ (fun h => (mem_insert.mp h).elim hie hi))
    have h₂ := ih (L.sweep e f) (fun i => L.sweep e (g i)) h₁
      (fun i => L.sweep_preserves _ (hg i))
    rw [L.sweep_avg] at h₂
    have h₃ := sum_le_sum (s := A) (fun i _ => L.sweep_contract e f (g i))
    rw [sum_insert he,add_comm (avg L.mass (fun x => (f x-g e x)^2)),← add_assoc]
    exact (L.sweep_residual e f (hg e)).trans
      (add_le_add (h₂.trans (add_le_add le_rfl h₃)) le_rfl)

/-- The conditional centers may be any functions of the complementary coordinates. -/
lemma efron_stein (f : (E → S) → ℝ) (g : E → (E → S) → ℝ)
    (hg : ∀ e, Omits e (g e)) :
    avg L.mass (fun x => f x ^ 2) ≤ (avg L.mass f)^2 +
      ∑ e, avg L.mass (fun x => (f x - g e x)^2) :=
  L.variance_over univ f g (fun i hi => (hi (mem_univ i)).elim) hg

end Law

end

end ReceiverTest.Cubic
