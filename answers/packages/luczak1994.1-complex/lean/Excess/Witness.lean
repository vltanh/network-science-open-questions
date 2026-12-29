module

public import Excess.Cross

@[expose] public section
open Finset Filter Set Topology
open scoped Classical
noncomputable section

namespace Excess



private theorem oneMore (m : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (I : ℝ → ℝ)
    (hm : Profile m) (hp : Mixture m T I) (x : ℝ) :
    1 - mass T x 0 + 1130/17017 * mass T x 3 ≤ I x := by
  have hv := (hp.mean x).tendsto_sum_nat.add (hp.tail x)
  rw [add_zero] at hv
  apply ge_of_tendsto hv
  filter_upwards [eventually_ge_atTop 4] with n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h := hp.pos x 2
    norm_num [sum_range_succ, hm.zero, hm.one, hm.two, hm.three, mass, hp.full] at *
    linarith
  | succ n hn ih =>
    have h := mul_le_mul_of_nonneg_right (hm.lower n (by omega)) (hp.pos x n).le
    rw [sum_range_succ]
    unfold mass at *
    linarith

/-- Recurrence bounds for the normalized excess weights certify a finite overshoot. See `thm:witness`. -/
theorem certificate (m : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (I : ℝ → ℝ)
    (hm : Profile m) (hp : Mixture m T I) (x a b c d e : ℝ)
    (hx : 15 ≤ x) (h₀ : mass T x 0 = a) (h₃ : mass T x 3 = 85085/82944 * e)
    (hb : 2*a ≤ 3*b) (hc : 2*x*b ≤ 7*c) (hd : 2*x*c ≤ 11*d)
    (he : 2*x*d ≤ 15*e) :
    1 + 4097/66528 * mass T x 0 ≤ I x ∧ 1 < I x := by
  have ha : 0 < a := h₀ ▸ hp.pos x 0
  have hb' : 0 < b := by linarith
  have hc' : 30*b ≤ 7*c := by nlinarith
  have hd' : 30*c ≤ 11*d := by nlinarith
  have he' : 30*d ≤ 15*e := by nlinarith
  have hk := oneMore m T I hm hp x
  rw [h₀,h₃] at hk
  rw [h₀]
  constructor <;> linarith

end Excess
