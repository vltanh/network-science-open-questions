module

public import Entrance.Profiles
public import Entrance.ProfileTest

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

private theorem subsequenceTest {α : Type} [TopologicalSpace α]
    {f : ℕ → α} {a : α} (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (f ∘ (φ ∘ ψ)) atTop (𝓝 a)) :
    Tendsto f atTop (𝓝 a) := by
  refine tendsto_def.mpr ?_
  intro U hU
  change ∀ᶠ n in atTop, f n ∈ U
  by_contra hfail
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop (not_eventually.mp hfail)
  obtain ⟨ψ, _, hψ⟩ := h φ hφ
  obtain ⟨n, hn⟩ := (hψ.eventually (show ∀ᶠ x in 𝓝 a, x ∈ U from hU)).exists
  exact hφ' (ψ n) hn

private theorem passageSandwich {q : ℕ → ℝ} {s : ℝ} {F : ℕ → ℝ → ℝ}
    {ρ : ℕ → ℕ} {lo hi p : ℝ → ℝ} (hρ : StrictMono ρ)
    (hb : PassageBounds q s F ρ lo hi)
    (hshift : ∀ u : ℝ, 0 < u → Tendsto (fun n => F n (u-s/q n)) atTop (𝓝 (p u))) :
    ∀ u : ℝ, 0 < u → lo u ≤ p u ∧ p u ≤ hi u := by
  intro u hu
  have hlim := (hshift u hu).comp hρ.tendsto_atTop
  obtain ⟨hlo, hhi⟩ := hb u hu
  constructor
  · by_contra! h
    obtain ⟨v, hv, hv'⟩ := exists_between h
    exact hv.not_ge (ge_of_tendsto hlim (hlo v hv'))
  · by_contra! h
    obtain ⟨v, hv, hv'⟩ := exists_between h
    exact hv'.not_ge (le_of_tendsto hlim (hhi v hv))

/-- The observed marking CDF at one intensity determines the normalized input moments and maximum.
See `thm:array-converse`. -/
theorem arrayConverse (N : ℕ → ℕ) (x : ∀ n, Fin (N n) → ℝ) (q : ℕ → ℝ)
    (s t K : ℝ) (F : ℕ → ℝ → ℝ) (p : ℝ → ℝ)
    (hN : ∀ n, 0 < N n) (hx : ∀ n i, 0 < x n i) (hq : ∀ n, 0 < q n) (hs : 0 < s)
    (hclock : ∀ n, ClockFacts (x n) (q n) s K (F n)) (hp : BrownianFacts s t p)
    (hpath : LimitFacts N x q s t (p 1) F)
    (hobs : ∀ u : ℝ, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (p u))) :
    Tendsto q atTop atTop ∧
    Tendsto (fun n => moment 3 (x n) / (moment 2 (x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => q n - 1 / moment 2 (x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (x n) / moment 2 (x n)) atTop (𝓝 0) := by
  obtain ⟨hdiv, hshift, hbound⟩ := compactBounds N x q s t K F p hN hx hq hs hclock hp hobs
  let f : ℕ → ℝ × ℝ × ℝ := fun n =>
    (residualDrift (x n) (q n), scaledCubic (x n) (q n), q n * largest (x n))
  have hlim : Tendsto f atTop (𝓝 (t, 1, 0)) := by
    apply subsequenceTest
    intro φ hφ
    obtain ⟨ψ, τ, b, c, hψ, hpr⟩ := extractWeights N x q hx hq hbound φ hφ
    let ρ := φ ∘ ψ
    have hρ : StrictMono ρ := hφ.comp hψ
    obtain ⟨lo, hi, hb, hpaths⟩ := hpath ρ τ b c hρ (hdiv.comp hρ.tendsto_atTop) hpr
    obtain ⟨rfl, rfl, hz⟩ := identifyProfile s t τ b p c lo hi hs hp
      hpr.nonneg hpr.sorted hpr.summable hpr.bound hpaths (passageSandwich hρ hb hshift)
    have hmax : Tendsto (fun k => q (ρ k) * largest (x (ρ k))) atTop (𝓝 0) := by
      rw [← hz 0]
      exact (hpr.weights 0).congr fun k => congrArg (q (ρ k) * ·) (ranked_zero (hx _))
    exact ⟨ψ, hψ, hpr.drift.prodMk_nhds (hpr.cubic.prodMk_nhds hmax)⟩
  have h2 : ∀ n, 0 < moment 2 (x n) := fun n =>
    sum_pos (fun i _ => pow_pos (hx n i) _) ⟨⟨0, hN n⟩, mem_univ _⟩
  exact ⟨hdiv, inputLimits q (fun n => moment 2 (x n)) (fun n => moment 3 (x n))
    (fun n => largest (x n)) t hq h2 hdiv hlim.fst_nhds hlim.snd_nhds.fst_nhds
    hlim.snd_nhds.snd_nhds⟩

end Entrance
