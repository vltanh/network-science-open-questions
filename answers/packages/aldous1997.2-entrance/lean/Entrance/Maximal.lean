module

public import Entrance.Symmetrize

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

open Fluctuation

private theorem measurable_good {n : ℕ} (x : Row n) (q s : ℝ) :
    MeasurableSet {a | avoidsEnds x q s a} := by
  unfold avoidsEnds
  simp_rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl

private theorem clock_zero {n : ℕ} {x : Row n} {q s : ℝ}
    (hx : ∀ i, 0 < x i) (hq : 0 < q) (hs : 0 < s) : avoidsEnds x q s 0 := by
  intro i S
  exact (div_pos (add_pos_of_pos_of_nonneg hs
    (sum_nonneg fun j _ => (mul_pos hq (hx j)).le)) hq).ne

/-- Independent exponential clocks have the required uniform fluctuation estimate.
See `lem:clock-estimate`. -/
theorem clockEstimate (n : ℕ) (x : Fin n → ℝ) (q s : ℝ)
    (hx : ∀ i, 0 < x i) (hq : 0 < q) (hs : 0 < s) : ClockEstimate x q s 128 := by
  let y := fun i => q*x i
  have hy : ∀ i, 0 < y i := fun i => mul_pos hq (hx i)
  let a : Row n → Row n := fun ω => if avoidsEnds x q s ω then ω else 0
  have hm : Measurable a :=
    Measurable.ite (measurable_good x q s) measurable_id measurable_const
  have hae : a =ᵐ[clocks y] id := by
    filter_upwards [service_ties_null hx hq s] with ω hω
    exact ite_eq_left hω
  have hgood : ∀ ω, avoidsEnds x q s (a ω) := by
    intro ω
    unfold a
    split
    · assumption
    · exact clock_zero hx hq hs
  have hl : ClockLaw x q (clocks y) a := by
    refine ⟨fun i => (measurable_pi_apply i).comp hm, ?_⟩
    intro D w hw
    rw [← joint_survival hy D w hw]
    apply measureReal_congr
    filter_upwards [hae] with ω hω
    simp only [hω, id_eq]
  obtain ⟨hi, he⟩ := error_moment hy
  have heq : (fun ω => error y (a ω)^2) =ᵐ[clocks y] (fun ω => error y ω ^ 2) :=
    hae.fun_comp (fun b => error y b ^ 2)
  refine ⟨Row n, inferInstance, clocks y, is_prob hy, a, fun ω => error y (a ω), hl, hgood, ?_,
    hi.congr heq.symm, (integral_congr_ae heq).le.trans he⟩
  intro ω u hu
  rw [exploration, drift, sub_sub_sub_cancel_right]
  exact error_controls hy (a ω) hu

/-- The marked graph converse with Brownian and limiting path inputs.
See `thm:graph-necessity`. -/
theorem graphNecessity (A : GraphArray) (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hp : BrownianFacts s t p) (hpath : LimitFacts A.N A.x A.q s t (p 1) (A.observation s))
    (hobs : ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact graphConverse A s t 128 p hs
    (fun n => clockEstimate _ _ _ _ (A.pos n) (A.rate n) hs) hp hpath hobs

/-- The mass law converse with a reference graph array and limiting path inputs.
See `thm:mass-necessity`. -/
theorem massNecessity (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s) (hp : BrownianFacts s t p)
    (hpath : LimitFacts A.N A.x A.q s t (p 1) (A.observation s))
    (hA : MassLimit A μ) (hB : MassLimit B μ)
    (href : ∀ u, 0 < u → Tendsto (fun n => B.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact massConverse A B μ s t 128 p hs
    (fun n => clockEstimate _ _ _ _ (A.pos n) (A.rate n) hs) hp hpath hA hB href

end Entrance
