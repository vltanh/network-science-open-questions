module

public import FiberBound.Balls
public import FiberBound.Cayley
public import FiberBound.Cover
public import FiberBound.InvBound

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

/-- Theorem 11 `thm:strictGap`.
Complement ports give a strict gap and periodic partitions approach the threshold. -/
theorem strictGap (H : Type) [Group H] [Fintype H] (k : ℕ)
    (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Vertex H) (S : Finset G) (a b : ℝ),
      presentation e S ∧ S.card = k^2 ∧
      IsLUB (finiteMeans H) a ∧ IsLUB (invariantMeans e) b ∧ IsLUB (periodicMeans e) b ∧
      b ∉ invariantMeans e ∧ b < a ∧ a < S.card ∧
      a = 2*(k:ℝ)^3/(k^2+1) ∧ b = 2*(k:ℝ)*(1-2/(k+1)^2) := by
  obtain ⟨G,iG,e,S,he,hS⟩ := cayleyModel H k hk hH
  let b : ℝ := 2 * packed k / (k+1)
  have htop : ∀ d ∈ invariantMeans e, d < b := invariantUpper e S he k hk hH
  have hbot : ∀ d ∈ upperBounds (periodicMeans e), b ≤ d := by
    intro d hd
    have hg := Filter.Tendsto.const_mul_atTop
      (show 0 < ((k:ℝ)+1)^2 by positivity) tendsto_natCast_atTop_atTop
    have h := (tendsto_const_nhds (x := b)).sub
      ((tendsto_const_nhds (x := 4*(k:ℝ)^2)).div_atTop hg)
    rw [sub_zero] at h
    apply le_of_tendsto h
    filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨z,hz,hval⟩ := periodicConstruction e S he k hk hH n hn
    exact hval.trans (hd hz)
  have hup : b ∈ upperBounds (invariantMeans e) := fun d hd => (htop d hd).le
  have hlo : b ∈ upperBounds (periodicMeans e) :=
    fun _ hd => hup (periodicInvariant e hd)
  have hs := (separation k (by exact_mod_cast hk)).2
  refine ⟨G,iG,e,S,2 * single k,b,he,hS,finiteThreshold H k hk hH,
    ⟨hup,fun d hd => hbot d (fun _ hz => hd (periodicInvariant e hz))⟩, ⟨hlo,hbot⟩,
    fun h => (htop b h).false, hs.1, ?_, ?_, ?_⟩
  · rw [hS,Nat.cast_pow]; exact hs.2
  · rw [single,mul_div_assoc]
  · unfold b packed
    field_simp

end FiberBound
