module

public import MayerRatios.BarrierDensity
public import MayerRatios.SectorPress
public import MayerRatios.SectorTie

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Sector Barrier Metric

/-- A uniformly bounded second moment about suitable centers under exponential tilts
gives a sector without accumulation of partition zeros. -/
theorem sectorFree {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (hv : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → ∃ b : ℝ,
      (1+x^2) * (∫ t, (t-b)^2 * Real.exp (-x*t) ∂τ) ≤ C * ∫ t, Real.exp (-x*t) ∂τ) :
    ∃ η : ℝ, 0 < η ∧ ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, |z.im| < η*z.re) →
      ∀ᶠ L : ℝ in atTop, ∀ z ∈ K,
        gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L)) z ≠ 0 := by
  let κ := Fluid.ofLaw ht
  obtain ⟨η,hη,hL⟩ := sectorLeader ht hv
  obtain ⟨P,_,hP,hI,hD⟩ := pressureDisk ht
  refine ⟨η,hη,fun K hk hK => Dominance.compact_transfer hk ?_⟩
  intro z hz
  have hi := hK z hz
  have hu : 0 < z.re := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hi) hη.le
  have hi' := hD _ _ hu hu
  rw [min_self,show z - (z.re:ℂ) = (z.im:ℂ)*Complex.I by
      rw [sub_eq_iff_eq_add',Complex.re_add_im],norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs] at hi'
  have hm := (P z - P z.re).abs_im_le_norm.trans_lt (hi'.trans_lt ((div_lt_iff₀ hu).mpr hi))
  rw [Complex.sub_im,hI _ hu,sub_zero] at hm
  have he := hP z hu
  have ⟨hd,hb⟩ := hL z (P z) hi he.1 hm he.2
  have h : κ.Leads z (P z) :=
    ⟨sub_eq_zero.mpr he.2,hd,fun t ht' => hb t (sub_eq_zero.mp ht')⟩
  have hn : z ≠ 0 := fun e => by simp [e] at hu
  obtain ⟨r,hr,hg⟩ := (dominant (law_laplace κ).2 hn h).2
  obtain ⟨T,hT⟩ := eventually_atTop.1 hg
  refine mem_prod_iff.mpr ⟨Set.Ici T,Ici_mem_atTop T,ball z r,ball_mem_nhds z hr,?_⟩
  exact fun a h => hT _ h.1 _ h.2

/-- A positive atom at the core suffices for a sector. -/
theorem atomSector {τ : Measure ℝ} (ht : Thresholds 1 τ) (hm : 0 < τ {1}) :
    ∃ η : ℝ, 0 < η ∧ ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, |z.im| < η*z.re) →
      ∀ᶠ L : ℝ in atTop, ∀ z ∈ K,
        gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L)) z ≠ 0 := by
  exact sectorFree ht (atomBound ht hm)

end
end MayerRatios
