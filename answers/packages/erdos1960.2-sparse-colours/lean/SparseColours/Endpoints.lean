module

public import SparseColours.CompactLaw

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n R Γ q r m : ℕ} [NeZero q] {C μ c δ u : ℝ}
open Real (sqrt exp)
variable {P : ℕ → ℝ}

open Filter Topology

lemma CrossLaw.normal (hv : CrossLaw μ C n P) (hn : 1 ≤ n) (m : ℕ) :
    let z := ((m:ℝ)-μ) / sqrt n
    (z ≤ 0 → z^2 * P m ≤ C) ∧ (0 ≤ z → z^2 * (1-P m) ≤ C) := by
  intro z
  have hp : 0 < sqrt n := by positivity
  have hh {p : ℝ} (h : ((m:ℝ)-μ)^2 * p ≤ C*n) : z^2*p ≤ C := by
    unfold z
    rw [div_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr h
  constructor
  · intro he
    unfold z at he
    rw [div_le_iff₀ hp, zero_mul] at he
    exact hh (by rw [sub_sq_comm]; exact hv.below m (sub_nonpos.mp he))
  · intro he
    unfold z at he
    rw [le_div_iff₀ hp, zero_mul] at he
    exact hh (hv.above m (sub_nonneg.mp he))

lemma decay_side {f z : ℕ → ℝ} (hz : Tendsto z atTop atTop)
    (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ (0 ≤ z n → (z n)^2 * f n ≤ C)) :
    Tendsto f atTop (𝓝 0) := by
  refine Tendsto.squeeze' tendsto_const_nhds ((hz.atTop_mul_atTop₀ hz).const_div_atTop C)
    (h.mono fun _ hh => hh.1) ?_
  filter_upwards [h,hz.eventually (eventually_gt_atTop 0)] with n hn ht
  rw [le_div_iff₀ (by positivity),mul_comm,← sq]
  exact hn.2 ht.le

theorem critical_extremes (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {m r : ℕ → ℕ} (hr : ∀ᶠ n in atTop, r n ≤ R*n) :
    (Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 0) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n (r n)) / Real.sqrt n) atTop atBot) ∧
    (Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n (r n)) / Real.sqrt n) atTop atTop) := by
  let z := fun n => ((m n:ℝ) - meanAt q n (r n)) / sqrt n
  let f := fun n => failureProb (Fin n) q (r n) (m n)
  obtain ⟨B,_,hv⟩ := law_uniform hq R
  constructor
  · constructor
    · intro hh
      apply tendsto_atBot.mpr
      intro b
      obtain ⟨a,ha,h⟩ := compact_law hq R (-b)
      filter_upwards [hr,h,hh.eventually_lt_const ha] with n hn h' he
      exact le_of_not_gt fun hb => he.not_ge ((h' _ hn _).1 (by simpa using hb.le))
    · intro hz
      have hz' : Tendsto (fun n => -z n) atTop atTop := tendsto_atTop.mpr fun b =>
        (tendsto_atBot.mp hz (-b)).mono (fun n h => by unfold z; linarith only [h])
      apply decay_side (C:=B) hz'
      filter_upwards [hv,hr,eventually_ge_atTop 1] with n h h' hn
      refine ⟨((h _ h').prob _).1,fun ht => ?_⟩
      rw [neg_sq]
      exact ((h _ h').normal hn _).1 (neg_nonneg.mp ht)
  · constructor
    · intro hh
      apply tendsto_atTop.mpr
      intro b
      obtain ⟨a,ha,h⟩ := compact_law hq R b
      filter_upwards [hr,h,hh.eventually_const_lt (show 1-a < 1 by linarith)] with n hn h' he
      exact le_of_not_gt fun hb => by linarith only [he,(h' _ hn _).2 hb.le]
    · intro hz
      have he : Tendsto (fun n => 1-f n) atTop (𝓝 0) := by
        apply decay_side (C:=B) hz
        filter_upwards [hv,hr,eventually_ge_atTop 1] with n h h' hn
        exact ⟨sub_nonneg.mpr ((h _ h').prob _).2, ((h _ h').normal hn _).2⟩
      simpa [f] using (tendsto_const_nhds (x:=(1:ℝ))).sub he

end SparseColours.Occ
