module

public import SparseColours.ProfileConvergence

/-! A diagonal limit on the rationals extends to a pointwise limit. -/

@[expose] public section
open Filter Topology Set
noncomputable section

namespace SparseColours.Profiles.Estimates

variable {f : ℕ → ℕ → ℝ → ℝ} {z : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (h : Estimates f z M)

include h

private lemma rational_approximation (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℚ, ∀ᶠ j in atTop, dist (f j 0 x) (f j 0 a) < ε := by
  obtain ⟨_,hj,_,hy,he⟩ :=
    eventually_prod_iff.mp ((h.close 0 x).eventually_lt_const hε)
  obtain ⟨_,hy',a,rfl⟩ := mem_closure_iff_nhds.mp (Rat.denseRange_cast x) _ hy
  exact ⟨a, hj.mono fun _ h' => he h' hy'⟩

private lemma cauchy {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (hr : ∀ a : ℚ, CauchySeq (fun j => f (τ j) 0 a)) (x : ℝ) :
    CauchySeq (fun j => f (τ j) 0 x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨a,ha⟩ := h.rational_approximation x he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hτ.tendsto_atTop.eventually ha)
  obtain ⟨L,hL⟩ := Metric.cauchySeq_iff.mp (hr a) _ he
  refine ⟨max N L, fun m hm n hn => ?_⟩
  have hm' := hN m (le_of_max_le_left hm)
  have hn' := hN n (le_of_max_le_left hn)
  have ha' := hL m (le_of_max_le_right hm) n (le_of_max_le_right hn)
  rw [dist_comm] at hn'
  exact (dist_triangle4 _ (f (τ m) 0 a) (f (τ n) 0 a) _).trans_lt
    (by linarith only [hm',ha',hn'])

lemma subsequence (hp : ∀ j x, f j 0 x ∈ Icc (0:ℝ) 1) :
    ∃ (τ : ℕ → ℕ) (F : ℝ → ℝ), StrictMono τ ∧
      ∀ x : ℝ, Tendsto (fun j => f (τ j) 0 x) atTop (𝓝 (F x)) := by
  let G (j : ℕ) (a : ℚ) : Icc (0:ℝ) 1 := ⟨f j 0 a, hp j a⟩
  obtain ⟨g,τ,hτ,hg⟩ := CompactSpace.tendsto_subseq G
  have hr : ∀ a : ℚ, CauchySeq (fun j => f (τ j) 0 a) := by
    intro a
    exact ((continuous_subtypeVal.tendsto (g a)).comp (tendsto_pi_nhds.mp hg a)).cauchySeq
  choose F hF using fun x => cauchySeq_tendsto_of_complete (h.cauchy hτ hr x)
  exact ⟨τ,F,hτ,hF⟩

end SparseColours.Profiles.Estimates
