module

public import MayerRatios.IslandLimit
public import MayerRatios.RodsSeries
public import MayerRatios.RodsIsolate

@[expose] public section

namespace MayerRatios.Rods.Islands

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

lemma total_marks (ν : Measure Label) (m : ℕ) :
    (ν.map (spread m)).real Set.univ = ν.real Set.univ := by
  have hm : Measurable (spread m) := by
    apply Measurable.of_eval
    intro j
    unfold spread
    fun_prop
  rw [Measure.real,Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,Measure.real]

/-- Local uniform convergence for a fixed finite law of marks. -/
theorem markConvergence {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (ν : Measure Label) [IsFiniteMeasure ν] (z : ℂ) :
    Tendsto (fun x : ℕ × ℂ => grand (ν.map (spread x.1)) τ none x.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (grand (ν.map base) τ none z)) := by
  let A (m n : ℕ) := coefficient (ν.map (spread m)) τ none n
  let M := ‖z‖ + 1
  have hv : ∀ᶠ w in 𝓝 z, ‖w‖ ≤ M :=
    ((continuous_norm.tendsto z).eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  refine tendsto_tsum_of_dominated_convergence
    (f := fun x : ℕ × ℂ => fun n => (A x.1 n : ℂ) * x.2^n)
    (Real.summable_pow_div_factorial (ν.real Set.univ * M)) (fun n => ?_) ?_
  · exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((markLimit ht ν n).comp tendsto_fst)).mul (tendsto_snd.pow n)
  filter_upwards [tendsto_snd.eventually hv] with x hx
  intro n
  obtain ⟨ha,hb⟩ := power_bound (μ := ν.map (spread x.1)) ht none n
  rw [total_marks] at hb
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha,norm_pow,mul_pow,← div_mul_eq_mul_div]
  exact mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hx n) (by positivity) (ha.trans hb)

lemma persistent_root {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ n, Differentiable ℂ (f n)) (hg : Differentiable ℂ g) (h₀ : g 0 ≠ 0)
    (hc : ∀ w, Tendsto (fun x : ℕ × ℂ => f x.1 x.2) (atTop ×ˢ 𝓝 w) (𝓝 (g w)))
    {z : ℂ} (hz : 0 < z.im) (he : g z = 0) :
    ∀ᶠ m in atTop, ∃ w : ℂ, 0 < w.im ∧ f m w = 0 := by
  by_contra h
  have hbad : ∀ n : ℕ, ∃ m ≥ n, ∀ w : ℂ, 0 < w.im → f m w ≠ 0 := by
    intro n
    obtain ⟨m,hm,hn⟩ := ((not_eventually.mp h).and_eventually (eventually_ge_atTop n)).exists
    exact ⟨m,hn,fun w hw he => hm ⟨w, hw, he⟩⟩
  choose k hk hn using hbad
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  let F (m : ℕ) := f (k m)
  refine isolated (F := F) (G := g) (U := {w : ℂ | 0 < w.im})
    hg (w₀ := 0) h₀
    (isOpen_lt continuous_const Complex.continuous_im) ?_ ?_ hz he
  · exact Eventually.of_forall fun m =>
      ⟨hf (k m), fun w hw => hn m w hw⟩
  intro w
  have hs : Tendsto (fun x : ℕ × ℂ => (k x.1,x.2)) (atTop ×ˢ 𝓝 w) (atTop ×ˢ 𝓝 w) :=
    (hk'.comp tendsto_fst).prodMk tendsto_snd
  exact (hc w).comp hs

/-- Every sufficiently thin approximation of a marked law having an upper-half-plane
zero has such a zero. -/
theorem markZeros {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (ν : Measure Label) [IsFiniteMeasure ν] {z : ℂ} (hz : 0 < z.im)
    (he : grand (ν.map base) τ none z = 0) :
    ∀ᶠ m in atTop, ∃ w : ℂ, 0 < w.im ∧ grand (ν.map (spread m)) τ none w = 0 := by
  exact persistent_root (g := grand (ν.map base) τ none) (f := fun m => grand (ν.map (spread m)) τ none)
    (fun _ => power_entire (power_bound ht none))
    (power_entire (power_bound ht none)) (by simp [grand_one])
    (markConvergence ht ν) hz he

end
end MayerRatios.Rods.Islands
