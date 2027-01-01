module

public import CliqueSubdivisions.BareRegularMeans

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

variable {n p : ℕ} {z η δ : ℝ}

lemma roots_grow {z : ℕ → ℝ} (hδ : 0 < δ)
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop) :
    Tendsto (fun n => roots n (z n) δ) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by positivity : 0 < δ/16)).comp hg)

private lemma roots_bound (hp : 2 ≤ p) (he : 1 ≤ δ/16 * p)
    (hg : 1 ≤ surplusScale n z) :
    surplusScale n z < ((roots n z δ:ℝ)+1)^p := by
  have hg' := zero_lt_one.trans_le hg
  calc
    _ = (surplusScale n z)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (surplusScale n z)^(δ/16 * p) := Real.rpow_le_rpow_of_exponent_le hg he
    _ = ((surplusScale n z)^(δ/16))^p := Real.rpow_mul_natCast hg'.le _ _
    _ < _ := pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (by positivity) (by omega)

private lemma volume_bounds {S : EdgeSet n} (hz : Forest.Small z)
    (hz' : z ≤ δ/128) (hη : η ≤ δ/128)
    (hs : |(coreSize S:ℝ)-meanSize n z| ≤ η * n * z^2)
    (hu : (coreSurplus S:ℝ) ≤ surplusScale n z) :
    (1-δ)*(surplusScale n z)/z ≤ volume S ∧
    (volume S:ℝ) ≤ (1+δ)*(surplusScale n z)/z := by
  have hz₀ := hz.pos
  obtain ⟨h₁,h₂,_⟩ := regular_means n hz
  have hδ := mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ (n:ℝ)*z^2)
  have hε := mul_le_mul_of_nonneg_right hη (by positivity : 0 ≤ (n:ℝ)*z^2)
  have hv : (volume S:ℝ) = 2*(coreSize S:ℝ) + coreSurplus S := by unfold volume; push_cast; rfl
  have he : ∀ a : ℝ, a * surplusScale n z / z = a*n*z^2 := by
    intro a
    unfold surplusScale
    field_simp
  have hg : (0:ℝ) ≤ n*z^3 := by positivity
  rw [surplusScale] at hu
  rw [he, he, hv]
  constructor
  · linarith only [h₁, (abs_le.mp hs).1, hδ, hε, hg, Nat.cast_nonneg (α:=ℝ) (coreSurplus S)]
  · linarith only [h₂, (abs_le.mp hs).2, hδ, hε, hg, hu]

private lemma surplus_bounds {S : EdgeSet n} (hp : 2 ≤ p)
    (hz : Forest.Small z) (hz' : z ≤ δ/128) (hη : η ≤ δ/128)
    (hu : |(coreSurplus S:ℝ)-meanSurplus n z| ≤ η * n * z^3)
    (hq : (coreMoment p S:ℝ) ≤ δ * surplusScale n z / 128) :
    (1-δ)*(surplusScale n z)/6 ≤ supply (host S) 3 ∧
    (coreCost S:ℝ) - coreSurplus S ≤ (1+δ)*(surplusScale n z)/2 := by
  have hz₀ := hz.pos
  obtain ⟨_,_,h₁,h₂⟩ := regular_means n hz
  have hδ := mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ (n:ℝ)*z^3)
  have hε := mul_le_mul_of_nonneg_right hη (by positivity : 0 ≤ (n:ℝ)*z^3)
  have hc : (coreCost S:ℝ) ≤ 4 * coreSurplus S + coreMoment p S := by
    exact_mod_cast moment_cost hp S
  have hh : (coreSurplus S:ℝ) ≤ supply (host S) 3 + (coreMoment p S:ℝ) := by
    exact_mod_cast moment_surplus hp S
  have hg : (0:ℝ) ≤ n*z^4 := by positivity
  unfold surplusScale at hq ⊢
  constructor
  · linarith only [h₁, (abs_le.mp hu).1, hδ, hε, hg, hh, hq]
  · linarith only [h₂, (abs_le.mp hu).2, hδ, hε, hg, hc, hq]

lemma regular_of_profile {S : EdgeSet n} (hp : 2 ≤ p) (he : 1 ≤ δ/16 * p)
    (hz : Forest.Small z) (hz' : z ≤ δ/128)
    (hg : 1 ≤ surplusScale n z) (hr : 3 ≤ roots n z δ)
    (hη : η ≤ δ/128) (hη' : η ≤ 1/24)
    (h : nearProfile (coreSize S) (coreSurplus S) n z η)
    (hq : (coreMoment p S:ℝ) ≤ δ * surplusScale n z / 128)
    (hq' : (coreMoment p S:ℝ) ≤ surplusScale n z) : Regular z δ S := by
  have hu := (Pivot.raw_scales hz hη' h).2.2.2
  obtain ⟨hl,hh⟩ := volume_bounds hz hz' hη h.2.2.2.1 hu
  obtain ⟨h₁,h₂⟩ := surplus_bounds hp hz hz' hη h.2.2.2.2 hq
  refine ⟨hl,hh,h₁,h₂,hu,?_⟩
  intro hb
  have hm : ((roots n z δ:ℝ)+1)^p ≤ coreMoment p S := by
    exact_mod_cast moment_hub p S (by omega) hb
  exact (roots_bound hp he hg).not_ge (hm.trans hq')

end Bare
end CliqueSubdivisions
