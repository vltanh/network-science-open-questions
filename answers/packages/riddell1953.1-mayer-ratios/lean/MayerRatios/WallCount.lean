module

public import MayerRatios.WallPressure

@[expose] public section

namespace MayerRatios.Counts

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {a b L t u x K : ℝ} {n : ℕ} {q : ℕ → ℝ}

/-- One term already forces a lower bound on the mass of a closed tail. -/
lemma single (h : Weights q) {A : Set ℝ} (hn : shortfall a t n ∈ A) :
    prob q t n ≤ event q a t A := by
  have hp (i) : 0 ≤ part q a t A i := by
    rw [part]
    split
    · exact h.prob_nonneg _ _
    exact le_rfl
  have hu := (h.sum a t A).summable.le_tsum n (fun i _ => hp i)
  rw [part,ite_eq_left hn,(h.sum a t A).tsum_eq] at hu
  exact hu

lemma price (h : Weights q) (ha : 0 < a) (hL : 1 ≤ L)
    (hz : Real.log (grand q t) / a ≤ t - 3 * Real.log L + K)
    (hu : 0 < u) (htrial : (u/(100*L))^(3*n) ≤ q n)
    (h₂ : prob q t n ≤ Real.exp (-a * b)) :
    b ≤ K + shortfall a t n + 3 * (n/a - 1) * Real.log L +
      3 * (n/a) * (Real.log 100 - Real.log u) := by
  have hl : 0 < L := by linarith
  have hg := h.total t
  have hs := mul_le_mul_of_nonneg_right htrial (pow_pos (Real.exp_pos t) n).le
  have hh := Real.log_le_log (by positivity) (hs.trans ((div_le_iff₀ hg).mp h₂))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hg.ne',
    Real.log_pow,Real.log_div hu.ne' (by positivity),Real.log_mul (by norm_num) hl.ne',
    Real.log_pow,Real.log_exp,Real.log_exp] at hh
  push_cast at hh
  rw [shortfall]
  field_simp
  linarith only [hh,(div_le_iff₀ ha).mp hz]

def allowanceWall (K : ℝ) := K + 36 + 39 * Real.log 100

lemma bound (h : Weights q) (ha : 0 < a) (hL : 1 ≤ L)
    (hz : Real.log (grand q t) / a ≤ t - 3 * Real.log L + K)
    (hu : 0 < u) (hu' : u ≤ 1) (htrial : (u/(100*L))^(3*n) ≤ q n)
    (h₂ : prob q t n ≤ Real.exp (-a * b)) (hr : n/a ≤ 1+12/L) :
    b ≤ allowanceWall K + shortfall a t n - 39 * Real.log u := by
  have hl : 0 < L := by linarith
  have h₁ : (n/a - 1) * Real.log L ≤ 12 := by
    refine (mul_le_mul_of_nonneg_right (by linarith : n/a - 1 ≤ 12/L)
      (Real.log_nonneg hL)).trans ?_
    calc
      _ ≤ 12/L * L := mul_le_mul_of_nonneg_left
        (by linarith only [Real.log_le_sub_one_of_pos hl]) (by positivity)
      _ = 12 := div_mul_cancel₀ _ hl.ne'
  have hhi : n/a ≤ 13 := hr.trans (by
    have h' : 12/L ≤ 12 := (div_le_iff₀ hl).mpr (by linarith)
    linarith)
  have h₃ := mul_le_mul_of_nonneg_right hhi
    (sub_nonneg.mpr (Real.log_le_log hu (by linarith : u ≤ 100)))
  rw [allowanceWall]
  linarith only [price h ha hL hz hu htrial h₂,h₁,h₃]

end
end MayerRatios.Counts
