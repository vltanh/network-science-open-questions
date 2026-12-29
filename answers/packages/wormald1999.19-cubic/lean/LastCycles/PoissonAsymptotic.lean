module

public import LastCycles.BlankProfile
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A : Type} {E F : Finset (A × A)} {a b i : ℕ} {e : A × A} {v : A}
variable [Fintype A] {q : A → ℕ} {R : Profile A} {x : ℝ} {d l j m : ℕ}
open Filter Topology

lemma trunc_ratio (d : ℕ) :
    Tendsto (fun x : ℝ => trunc (d+1) x / x^d) atTop (𝓝 (1/d.factorial)) := by
  induction d with
  | zero => simp [trunc]
  | succ d ih =>
    have hh := (ih.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).add_const
      (1/((d+1).factorial:ℝ))
    rw [mul_zero,zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [trunc_step (d+1),pow_succ]
    field_simp

lemma ratio_lead (hd : 1 ≤ d) :
    Tendsto (fun x : ℝ => x * (poisson (d-1) x / poisson d x))
      atTop (𝓝 ((d:ℝ)-1)) := by
  cases d with
  | zero => omega
  | succ d =>
    rw [Nat.succ_sub_one,Nat.cast_succ,add_sub_cancel_right]
    cases d with
    | zero => simp
    | succ d =>
      have ht := (trunc_ratio d).div (trunc_ratio (d+1)) (by positivity)
      have he : (1/(d.factorial:ℝ)) / (1/((d+1).factorial:ℝ)) = (d+1:ℕ) := by
        rw [Nat.factorial_succ,Nat.cast_mul]; field_simp
      rw [he] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      simp only [Pi.div_apply,poisson_eq,pow_succ]
      field_simp

lemma ratio_zero (hd : 1 ≤ d) :
    Tendsto (fun x : ℝ => poisson (d-1) x / poisson d x) atTop (𝓝 0) := by
  have hh := (ratio_lead hd).mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  field_simp

lemma ratio_below (hd : 1 ≤ d) (hj : j ≤ d) :
    Tendsto (fun x : ℝ => poisson j x / poisson d x) atTop
      (𝓝 (if j = d then 1 else 0)) := by
  rcases hj.eq_or_lt with h|h
  · rw [h,ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact (div_self (poisson_pos hd hx).ne').symm
  rw [ite_eq_right h.ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ratio_zero hd)
    ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using
      div_nonneg (poisson_nonneg _ hx) (poisson_nonneg _ hx)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using
    div_le_div_of_nonneg_right (poisson_order (show j ≤ d-1 by omega) hx)
      (poisson_nonneg _ hx)

def logSlope (d : ℕ) (x : ℝ) := poisson (d-1) x / poisson d x - 1

lemma logSlope_limit (hd : 1 ≤ d) : Tendsto (logSlope d) atTop (𝓝 (-1)) := by
  have hh := (ratio_zero hd).sub_const 1
  rw [zero_sub] at hh
  exact hh

lemma poisson_power_deriv (hd : 1 ≤ d) (m : ℕ) (hx : 0 ≤ x) :
    HasDerivAt (fun y => poisson d y ^ m)
      ((m:ℝ) * logSlope d x * poisson d x ^ m) x := by
  refine ((poisson_deriv d x).fun_pow m).congr_deriv ?_
  have hp := poisson_pos hd hx
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one,pow_succ,logSlope]
    field_simp

end LastCycles
