module

public import MayerRatios.SoftDefs
public import MayerRatios.BarrierLapOrder
public import MayerRatios.RootSymmetry

@[expose] public section

namespace MayerRatios.Soft.Ordered

open Filter Finset MeasureTheory Test Jacobi
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {L : ℝ} {ι : Type}

/-- Boundary weights include the free left endpoint before any particle is placed. -/
structure Boundary (p : ℝ → ℝ) : Prop where
  meas : Measurable p
  bounds : ∀ t, p t ∈ Set.Icc (0:ℝ) 1

lemma vacant : Boundary (fun _ => 1) :=
  ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩

lemma Boundary.next (hp : Boundary p) (hf : Law f) (y : ℝ) : Boundary (place f p y) := by
  refine ⟨(gap_meas hf).mul (hp.meas.comp
    (measurable_const.add (measurable_id.max measurable_const))), fun t => ?_⟩
  exact ⟨mul_nonneg (gap_mem hf t).1 (hp.bounds _).1,
    (mul_le_of_le_one_right (gap_mem hf t).1 (hp.bounds _).2).trans (gap_mem hf t).2⟩

def step (p : ℝ → ℝ) (L y : ℝ) := if y ∈ Set.Icc (0:ℝ) L then p y else 0

variable [Fintype ι]

def base (f : Space 1 → ℝ) (p : ℝ → ℝ) (L : ℝ) (x : ι → Space 1) :=
  Canon.gas f (sectionBox L) x * ∏ i, p (x i 0)

def least (f : Space 1 → ℝ) (p : ℝ → ℝ) (L : ℝ) (i : ι) (x : ι → Space 1) :=
  if Gap.first i x then base f p L x else 0

lemma outside {x : ι → Space 1} (hx : ¬∀ i, x i ∈ sectionBox L) :
    base f p L x = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hx
  have hz : inside (sectionBox L) x = 0 :=
    prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)
  rw [base, Canon.gas, hz, zero_mul, zero_mul]

/-- The factors at the new leftmost particle and the translated boundary factors
combine into the updated state on every remaining label. -/
lemma update (f : Space 1 → ℝ) (p : ℝ → ℝ) (x : ι → Space 1) (y : Space 1)
    (hx : ∀ i, 0 ≤ x i 0) :
    (∏ i, (1 - f (x i))) * (∏ i, p (translate x y i 0)) =
      p (y 0) * (∏ i, place f p (y 0) (x i 0)) := by
  rw [Fintype.prod_option, Gap.at_none, mul_left_comm, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [place, gap, Gap.as_constant, max_eq_left (hx i), Gap.at_some, Pi.add_apply, add_comm]

lemma translated (hf : Law f) (p : ℝ → ℝ) (L : ℝ) (x : ι → Space 1) (y : Space 1) :
    least f p L none (translate x y) =
      step p L (y 0) * base f (place f p (y 0)) (L - y 0) x := by
  have he := Barrier.Interval.in_interval (L := L) x y
  by_cases h : y 0 ∈ Set.Icc (0:ℝ) L ∧ (∀ i, x i ∈ sectionBox (L - y 0))
  · obtain ⟨hm,hcov⟩ := he.mpr h
    have hx (i : ι) := ((Gap.in_box _).mp (h.2 i)).1
    rw [least, ite_eq_left hm, base, Canon.gas, Region.covers hcov, one_mul,
      Barrier.Interval.translated_weight hf.toRepulsive, mul_assoc, update f p x y hx,
      step, ite_eq_left h.1, base, Canon.gas, Region.covers h.2, one_mul, mul_left_comm]
  have hz : least f p L none (translate x y) = 0 := by
    rw [least]
    split
    · exact outside fun q => h (he.mp ⟨by assumption,q⟩)
    rfl
  rw [hz, step]
  split
  · rw [outside (show ¬∀ i, x i ∈ sectionBox (L-y 0) from fun q => h ⟨by assumption,q⟩), mul_zero]
  rw [zero_mul]

end
end MayerRatios.Soft.Ordered
