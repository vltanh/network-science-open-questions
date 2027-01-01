module

public import Entrance.Rigidity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Entrance

variable {V : Type} [Fintype V]

open Filter Topology

/-- The exploration parameters recover the original normalized moments. See `prop:converse`. -/
theorem inputLimits (q s z m : ℕ → ℝ) (t : ℝ)
    (hq : ∀ n, 0 < q n) (hs : ∀ n, 0 < s n)
    (hu : Filter.Tendsto q Filter.atTop Filter.atTop)
    (hd : Filter.Tendsto (fun n => (q n)^2 * s n - q n) Filter.atTop (nhds t))
    (hc : Filter.Tendsto (fun n => (q n)^3 * z n) Filter.atTop (nhds 1))
    (hm : Filter.Tendsto (fun n => q n * m n) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => z n / (s n)^3) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n => q n - 1 / s n) Filter.atTop (nhds t) ∧
    Filter.Tendsto (fun n => m n / s n) Filter.atTop (nhds 0) := by
  have mul : Tendsto (fun n => q n * s n) atTop (𝓝 1) := by
    have step := (hd.div_atTop hu).add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at step
    refine step.congr' (Eventually.of_forall fun n => ?_)
    have h := (hq n).ne'
    field_simp
    ring
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  refine ⟨?_,?_,?_⟩
  · have step := hc.div (mul.pow 3) (pow_ne_zero _ h1)
    rw [one_pow, div_one] at step
    refine step.congr' (Eventually.of_forall fun n => ?_)
    change (q n)^3 * z n / (q n * s n)^3 = _
    have h := (hq n).ne'
    have g := (hs n).ne'
    field_simp
  · have step := hd.div mul h1
    rw [div_one] at step
    refine step.congr' (Eventually.of_forall fun n => ?_)
    change ((q n)^2 * s n - q n) / (q n * s n) = _
    have h := (hq n).ne'
    have g := (hs n).ne'
    field_simp
  · have step := hm.div mul h1
    rw [zero_div] at step
    refine step.congr' (Eventually.of_forall fun n => ?_)
    change q n * m n / (q n * s n) = _
    have h := (hq n).ne'
    have g := (hs n).ne'
    field_simp

end Entrance
