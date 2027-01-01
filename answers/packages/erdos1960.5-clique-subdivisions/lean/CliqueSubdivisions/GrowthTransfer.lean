module

public import CliqueSubdivisions.GrowthClock

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

namespace Growth

private lemma normal_continuous (x : ℝ) : ContinuousAt (cdf (gaussianReal 0 1)) x := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have he := (cdf (gaussianReal 0 1)).measure_singleton x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at he
  rw [(cdf (gaussianReal 0 1)).mono.continuousAt_iff_leftLim_eq_rightLim,
    StieltjesFunction.rightLim_eq]
  exact le_antisymm ((cdf (gaussianReal 0 1)).mono.leftLim_le le_rfl) he

/-- Condition on the size of an independent edge set and reveal a common random order. -/
private lemma prefix_bound {n : ℕ} (m : ℕ) {P : EdgeSet n → Prop} (hP : Monotone P)
    {s : ℝ → ℝ} (hs : StrictMono s) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (x δ : ℝ) :
    let q := prob uniformOrder (fun π => P (reveal π m))
    let e := prob (independent p) (fun S : EdgeSet n => δ ≤ |s S.card - x|)
    (s m ≤ x - δ → q ≤ prob (independent p) P + e) ∧
    (x + δ ≤ s m → prob (independent p) P ≤ q + e) := by
  let F (k : ℕ) := prob uniformOrder (fun π => P (reveal π k))
  let G (S : EdgeSet n) := F S.card
  let E (S : EdgeSet n) := δ ≤ |s S.card - x|
  have hF : Monotone F := fun _ _ h =>
    prob_mono uniform_nonneg fun π => hP (reveal_mono π h)
  have hu (k : ℕ) : F k ≤ 1 := prob_one uniform_nonneg (uniform_sum _) _
  have hl (k : ℕ) : 0 ≤ F k := prob_nonneg uniform_nonneg _
  have hw : ∀ S : EdgeSet n, 0 ≤ independent p S := independent_nonneg hp.1 hp.2
  dsimp only
  rw [random_prefix p P]
  constructor
  · intro h
    have he := mixture_le hw E (fun _ => F m) G (fun _ => hu _) (fun _ => hl _) (by
      intro S hS
      apply hF
      apply (Nat.cast_le (α := ℝ)).mp
      apply hs.le_iff_le.mp
      linarith only [h, (abs_lt.mp (lt_of_not_ge hS)).1])
    rw [← sum_mul, independent_sum, one_mul] at he
    exact he
  intro h
  have he := mixture_le hw E G (fun _ => F m) (fun _ => hu _) (fun _ => hl _) (by
    intro S hS
    apply hF
    apply (Nat.cast_le (α := ℝ)).mp
    apply hs.le_iff_le.mp
    linarith only [h, (abs_lt.mp (lt_of_not_ge hS)).2])
  rw [← sum_mul, independent_sum, one_mul] at he
  exact he

namespace Regime

variable {D : ℕ} {b : ℕ → ℕ} (h : Regime D b)
include h

lemma fixed (m : ℕ → ℕ) :
    let s := fun n => growthScale n D (b n) (m n)
    let q := fun n => prob uniformOrder (fun π : Ordering n => hubs D (b n) (reveal π (m n)))
    let F := cdf (gaussianReal 0 1)
    (∀ x : ℝ, Tendsto s atTop (𝓝 x) → Tendsto q atTop (𝓝 (F x))) ∧
    (Tendsto s atTop atBot → Tendsto q atTop (𝓝 0)) ∧
    (Tendsto s atTop atTop → Tendsto q atTop (𝓝 1)) := by
  intro s q F
  let A (t : ℝ) (n : ℕ) := prob (independent (probability D b t n)) (hubs (n := n) D (b n))
  let e (t δ : ℝ) (n : ℕ) := prob (independent (probability D b t n))
    (fun S : EdgeSet n => δ ≤ |growthScale n D (b n) S.card - t|)
  have hA (t : ℝ) : Tendsto (A t) atTop (𝓝 (F t)) := by
    rw [show F = cdf (gaussianReal 0 1) from rfl, cdf_eq_real]
    exact h.independent_limit t
  have he (t : ℝ) {δ : ℝ} (hδ : 0 < δ) : Tendsto (e t δ) atTop (𝓝 0) := by
    have ht := (h.clock t).div_const (δ^2)
    rw [zero_div] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => prob_nonneg (weights D b t n) _)
      (fun n => prob_sq_bound (weights D b t n) (fun S => growthScale n D (b n) S.card - t) hδ)
  have cmp (t δ : ℝ) : ∀ᶠ n in atTop,
      (s n ≤ t - δ → q n ≤ A t n + e t δ n) ∧
      (t + δ ≤ s n → A t n ≤ q n + e t δ n) := by
    filter_upwards [h.scale_strict] with n hn
    exact prefix_bound (m n) (hubs_mono D (b n)) hn (probability_mem D b t n) t δ
  have lower {z t : ℝ} (hz : z < F t) {δ : ℝ} (hδ : 0 < δ)
      (hs : ∀ᶠ n in atTop, t + δ ≤ s n) : ∀ᶠ n in atTop, z < q n := by
    have hlim := (hA t).sub (he t hδ)
    rw [sub_zero] at hlim
    filter_upwards [hs, cmp t δ, hlim.eventually_const_lt hz] with n hn hc ha
    exact ha.trans_le (sub_le_iff_le_add.mpr (hc.2 hn))
  have upper {z t : ℝ} (hz : F t < z) {δ : ℝ} (hδ : 0 < δ)
      (hs : ∀ᶠ n in atTop, s n ≤ t - δ) : ∀ᶠ n in atTop, q n < z := by
    have hlim := (hA t).add (he t hδ)
    rw [add_zero] at hlim
    filter_upwards [hs, cmp t δ, hlim.eventually_lt_const hz] with n hn hc ha
    exact (hc.1 hn).trans_lt ha
  refine ⟨?_, ?_, ?_⟩
  · intro x hs
    have hc : Tendsto F (𝓝 x) (𝓝 (F x)) := normal_continuous x
    apply tendsto_order.mpr
    constructor
    · intro z hz
      obtain ⟨t, ht, ht'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[<] x, t < x from self_mem_nhdsWithin).and
        ((hc.eventually_const_lt hz).filter_mono nhdsWithin_le_nhds)).exists
      refine lower ht' (half_pos (sub_pos.mpr ht)) ?_
      exact (hs.eventually_const_lt (by linarith only [ht])).mono fun _ h => h.le
    intro z hz
    obtain ⟨t, ht, ht'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] x, x < t from self_mem_nhdsWithin).and
      ((hc.eventually_lt_const hz).filter_mono nhdsWithin_le_nhds)).exists
    refine upper ht' (half_pos (sub_pos.mpr ht)) ?_
    exact (hs.eventually_lt_const (by linarith only [ht])).mono fun _ h => h.le
  · intro hs
    apply tendsto_order.mpr
    refine ⟨fun z hz => Eventually.of_forall fun n => hz.trans_le
      (prob_nonneg uniform_nonneg _), ?_⟩
    intro z hz
    obtain ⟨t, ht⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually_lt_const hz).exists
    exact upper ht zero_lt_one (hs.eventually (eventually_le_atBot _))
  intro hs
  apply tendsto_order.mpr
  refine ⟨?_, fun z hz => Eventually.of_forall fun n =>
    (prob_one uniform_nonneg (uniform_sum _) _).trans_lt hz⟩
  intro z hz
  obtain ⟨t, ht⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually_const_lt hz).exists
  exact lower ht zero_lt_one (hs.eventually (eventually_ge_atTop _))

end Regime

end Growth

end CliqueSubdivisions
