module

public import MayerRatios.IslandImage
public import MayerRatios.IslandSeries
public import MayerRatios.IslandSum
public import MayerRatios.RodsZeros

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Rods Rods.Islands

lemma Rods.facing_sites {x h d a t : ℝ} (hx : 1 ≤ x) (hh : 0 < h) (hl : h < 1)
    (hd : 1 ≤ d) (ha : 0 < a) (hp : 0 < t) :
    (∀ p ∈ facing x h d a t, 0 < p.2) ∧ ((facing x h d a t).map Prod.fst).Nodup := by
  constructor
  · simp only [facing,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> dsimp <;> positivity
  simp only [facing,List.map_cons,List.map_nil,List.nodup_cons,List.nodup_nil,List.mem_cons,
    List.not_mem_nil,or_false,and_true,not_or,not_false_eq_true]
  repeat' first | constructor | intro hc; linarith

/-- Uniform activity on unions of at most six intervals tests convexity of the gap cost. -/
theorem intervals {τ : Measure ℝ} (ht : Thresholds 1 τ) :
    (∀ x h : ℝ, 0 < h → τ.real (Set.Iic x) * τ.real (Set.Iic (x+2*h)) ≤
      τ.real (Set.Iic (x+h))^2) ↔
    ∀ (A : List (ℝ × ℝ)), A.length ≤ 6 → ∀ z : ℂ,
      gasSum (thresholdGas τ) {x | ∃ p ∈ A, x 0 ∈ Set.Ico p.1 p.2} z = 0 →
      z.im = 0 ∧ z.re < 0 := by
  constructor
  · intro hc A _ z he
    obtain ⟨hf,hm⟩ := uniformSum ht A 1 zero_le_one
    apply negative_axis (μ := volume.restrict (region A)) ht hc none
    simpa only [ENNReal.ofReal_one,one_smul,Complex.ofReal_one,one_mul] using (hm z).trans
      (show gasSum (thresholdGas τ) (region A) ((1:ℝ)*z) = 0 by simpa only [Complex.ofReal_one,one_mul,region] using he)
  intro H
  by_contra hc
  obtain ⟨x,h,d,t,hx,hh,hw,hd,_,ha,hp,z,hz,he⟩ := facingObstruction ht hc
  let A := facing x h d (allowed τ d) t
  obtain ⟨hpos,hsep⟩ := facing_sites hx hh hw hd ha hp
  obtain ⟨hf,hb,hm⟩ := markImage hpos hsep
  rw [← hb] at he
  obtain ⟨m,hm',w,hw',hw₀⟩ := (hm.and (markZeros ht (marks A) hz he)).exists
  let B := A.map (attach m)
  let b := (u m ^ 2)⁻¹
  have hbp : 0 < b := by unfold b u; positivity
  rw [hm', (uniformSum ht B b hbp.le).2] at hw₀
  have hh' := (H B (by simp [B,A,facing]) _ hw₀).1
  exact (show 0 < ((b:ℂ)*w).im by simpa using mul_pos hbp hw').ne hh'.symm

end
end MayerRatios
