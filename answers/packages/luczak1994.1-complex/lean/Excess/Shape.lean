module

public import Excess.Slope

@[expose] public section
open Finset Filter Set Topology
open scoped Classical
noncomputable section

namespace Excess



private theorem abel (m : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (I : ℝ → ℝ)
    (hm : Profile m) (hp : Mixture m T I) (x : ℝ) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, diff m i * T (i+1) x) atTop (𝓝 (I x)) := by
  have ha : Antitone (fun n => T n x) :=
    antitone_nat_of_succ_le fun n => (sub_pos.mp (hp.pos x n)).le
  have ht (n : ℕ) : 0 ≤ T n x :=
    le_of_tendsto (hp.tail x) ((eventually_ge_atTop n).mono fun _ h => ha h)
  have hv := (hp.tail x).const_mul (m 3)
  rw [mul_zero] at hv
  have hz : Tendsto (fun n => m n * T n x) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (upper m hm n).1 (ht n))
      (fun n => mul_le_mul_of_nonneg_right (upper m hm n).2 (ht n)) hv
  have h := (hp.mean x).tendsto_sum_nat.add hz
  rw [add_zero] at h
  have he (n : ℕ) :
      (∑ i ∈ Finset.range n, diff m i * T (i+1) x) =
      (∑ i ∈ Finset.range n, m i * mass T x i) + m n * T n x := by
    induction n with
    | zero => simp [hm.zero]
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, ih]
      unfold diff mass
      ring
  simp_rw [he]
  exact h

private theorem secants (m : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (I : ℝ → ℝ)
    (hm : Profile m) (hp : Mixture m T I) (x y : ℝ) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, diff m i * rate T i x y) atTop
      (𝓝 ((I y - I x) / (T 3 y - T 3 x))) := by
  have h := ((abel m T I hm hp y).sub (abel m T I hm hp x)).div_const (T 3 y - T 3 x)
  simp_rw [rate, div_eq_mul_inv, ← mul_assoc, ← sum_mul, mul_sub, sum_sub_distrib]
  simpa only [div_eq_mul_inv] using h

/-- Ordered densities transfer the sign change in the increments to the mixture. See `thm:transfer`. -/
theorem transfer (m : ℕ → ℝ) (T f : ℕ → ℝ → ℝ) (I : ℝ → ℝ)
    (hm : Profile m) (hp : Mixture m T I) (hd : Density T f) :
    StrictPeakCondition I := by
  intro x y z ha hb
  let g (i : ℕ) := diff m i * rate T i x y - diff m i * rate T i y z
  have h₀ : 0 < g 0 :=
    sub_pos.mpr (mul_lt_mul_of_pos_left ((slopeOrder T f hd x y z ha hb 0).1 (by decide))
      ((driftSign m hm).1 0 (by decide)))
  have hpos (i : ℕ) : 0 ≤ g i := by
    obtain ⟨hu,he,hl⟩ := slopeOrder T f hd x y z ha hb i
    apply sub_nonneg.mpr
    rcases lt_trichotomy i 2 with h|h|h
    · exact mul_le_mul_of_nonneg_left (hu h).le ((driftSign m hm).1 i (by omega)).le
    · exact le_of_eq (congrArg (fun t => diff m i * t) (he h))
    · exact mul_le_mul_of_nonpos_left (hl h).le ((driftSign m hm).2 i (by omega)).le
  have ht := (secants m T I hm hp x y).sub (secants m T I hm hp y z)
  have hle : g 0 ≤ (I y - I x) / (T 3 y - T 3 x) - (I z - I y) / (T 3 z - T 3 y) := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← sum_sub_distrib]
    exact single_le_sum (f := g) (fun i _ => hpos i) (mem_range.mpr hn)
  by_contra! h
  have h₁ := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.1)
    (sub_nonneg.mpr (densityRise hd 2 ha).le)
  have h₂ := div_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr (densityRise hd 2 hb).le)
  linarith

end Excess
