module

public import TopLine.Cumulative

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TopLine


set_option maxHeartbeats 650000 in
/-- The first lower coefficient under unrestricted and safe propagation. See `lem:one`. -/
theorem coefficientsOne (r : ℝ) (hr : 1 ≤ r) (b : ℝ) :
    (3*r+3)/(3*r+2) * (two (3*r-1)*adjacent r + one (3*r) (2*r)) / two (3*r) =
      adjacent (r+1) ∧
    (3*r+3)/(3*r+2) * ((two (3*r-1)-5/4)*b + one (3*r) (2*r)-1/2) /
      (two (3*r)-5/4) =
      (3*r-1)/(3*r)*b + (12*r+7)/(3*(3*r+2)) := by
  have r0 : 0 < r := by linarith
  have ha : 0 < 6*r-1 := by linarith
  have hb : 0 < 6*(r+1)-1 := by linarith
  have hc : 0 < two (3*r)-5/4 := by unfold two; nlinarith
  have hd : 0 < two (3*r) := by unfold two; positivity
  unfold adjacent
  constructor <;> field_simp (disch := first | positivity | linarith) <;> unfold two one <;> ring

set_option maxHeartbeats 700000 in
/-- A product formula for the normalized coefficient difference. See `thm:correction`. -/
theorem correction (b : ℕ → ℝ) (hb : b 1 = 3/5)
    (hs : ∀ r : ℕ, 1 ≤ r → b (r+1) = (3*(r:ℝ)-1)/(3*r)*b r + (12*r+7)/(3*(3*r+2)))
    (r : ℕ) (hr : 1 ≤ r) :
    b r - adjacent r = product r/10 - (r:ℝ)/((3*r-1)*(6*r-1)) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [hb, product, adjacent]
  | succ r hr ih =>
    have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
    have r0 : (0:ℝ) < r := by linarith
    have ha : 0 < 6*(r:ℝ)-1 := by linarith
    have hb : 0 < 6*((r:ℝ)+1)-1 := by linarith
    have hc : 0 < 3*(r:ℝ)-1 := by linarith
    have hd : 0 < 3*((r:ℝ)+1)-1 := by linarith
    rw [hs r hr, sub_eq_iff_eq_add.mp ih]
    unfold adjacent product
    rw [prod_Ico_succ_top hr]
    push_cast
    field_simp (disch := first | positivity | linarith)
    ring

/-- Exchanging limits with a uniform tail bound. See `thm:exchange`. -/
theorem exchange (f : ℕ → ℕ → ℝ) (s p e : ℕ → ℝ) (a : ℝ)
    (hf : ∀ r, Tendsto (fun n => f n r) atTop (𝓝 (p r)))
    (hp : Tendsto p atTop (𝓝 a)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ r, ∀ᶠ n in atTop, |s n - f n r| ≤ e r) :
    Tendsto s atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h3 : 0 < ε/3 := by linarith
  obtain ⟨r, h1, h2⟩ := ((Metric.tendsto_nhds.mp hp (ε/3) h3).and
    (Metric.tendsto_nhds.mp he (ε/3) h3)).exists
  filter_upwards [h r, Metric.tendsto_nhds.mp (hf r) (ε/3) h3] with n hn hh
  simp only [Real.dist_eq, sub_zero] at h1 h2 hh ⊢
  linarith [le_abs_self (e r), abs_sub_le (s n) (f n r) a, abs_sub_le (f n r) (p r) a]

end TopLine
