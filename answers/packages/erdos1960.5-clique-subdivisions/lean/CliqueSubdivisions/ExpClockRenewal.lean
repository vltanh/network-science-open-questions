module

public import CliqueSubdivisions.ExpClockDensity

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Arrival.Exponential

open MeasureTheory ProbabilityTheory

attribute [local instance] unitProbability

lemma gamma_zero (d : ℕ) (ω : Ω) : Γ d 0 ω = 0 := by simp [Γ]

lemma gamma_succ (d k : ℕ) (ω : Ω) : Γ d (k+1) ω = Γ d k ω + gap d k ω :=
  sum_range_succ _ _

lemma gamma_push (d b : ℕ) (x : ℝ) (ω : Ω) :
    Γ d (b+1) (push d x ω) = Γ d b ω + x := by
  simp [Γ,sum_range_succ',gap,push]

lemma gamma_push_other {d e : ℕ} (h : e ≠ d) (b : ℕ) (x : ℝ) (ω : Ω) :
    Γ e b (push d x ω) = Γ e b ω := by
  simp [Γ,gap,push,h]

lemma strict_ae : ∀ᵐ ω ∂law, ∀ d : ℕ, StrictMono (fun b => Γ d b ω) := by
  refine ae_all_iff.mpr fun d => ?_
  have h : ∀ᵐ ω ∂law, ∀ i, 0 < gap d i ω :=
    ae_all_iff.mpr fun i => (gap_law d i).quasiMeasurePreserving.ae exp_positive
  filter_upwards [h] with ω hω
  apply strictMono_nat_of_lt_succ
  intro i
  exact (lt_add_of_pos_right _ (hω i)).trans_eq (gamma_succ d i ω).symm

/-- The event that b is the last arrival by time a. -/
def block (d : ℕ) (a : ℝ) (b : ℕ) : Set Ω :=
  {ω | Γ d b ω ≤ a ∧ a < Γ d (b+1) ω}

/-- Remaining waiting times at a on the event that b arrivals have occurred. -/
def advance (d : ℕ) (a : ℝ) (b : ℕ) (ω : Ω) : Ω := fun p =>
  if p.1 = d then if p.2 = 0 then Γ d (b+1) ω - a else gap d (b+p.2) ω else ω p

lemma block_measurable (d : ℕ) (a : ℝ) (b : ℕ) : MeasurableSet (block d a b) :=
  (measurableSet_le (gamma_measurable d b) measurable_const).inter
    (measurableSet_lt measurable_const (gamma_measurable d (b+1)))

lemma advance_measurable (d : ℕ) (a : ℝ) (b : ℕ) : Measurable (advance d a b) := by
  apply Measurable.of_eval
  rintro ⟨i,j⟩
  by_cases he : i = d
  · by_cases hj : j = 0
    · simp only [advance,he,hj,↓reduceIte]
      exact (gamma_measurable d (b+1)).sub measurable_const
    · simp only [advance,he,hj,↓reduceIte]
      exact (gap_law d (b+j)).measurable
  · simp only [advance,he,↓reduceIte]
    exact (gap_law i j).measurable

lemma advance_zero (d : ℕ) (a x : ℝ) (ω : Ω) :
    advance d a 0 (push d x ω) = push d (x-a) ω := by
  funext p
  obtain ⟨i,j⟩ := p
  by_cases he : i = d
  · subst i
    cases j <;> simp [advance,gamma_push,gamma_zero,push,gap]
  · simp [advance,push,he]

lemma advance_succ (d b : ℕ) (a x : ℝ) (ω : Ω) :
    advance d a (b+1) (push d x ω) = advance d (a-x) b ω := by
  funext p
  obtain ⟨i,j⟩ := p
  by_cases he : i = d
  · subst i
    cases j with
    | zero => simp only [advance,↓reduceIte,gamma_push]; ring
    | succ j => simp [advance,push,gap,Nat.add_assoc]
                rw [show b+(1+(j+1))-1 = b+(j+1) by omega]
  · simp [advance,push,he]

lemma gamma_advance (d b k : ℕ) (a : ℝ) (ω : Ω) :
    Γ d (k+1) (advance d a b ω) = Γ d (b+(k+1)) ω - a := by
  induction k with
  | zero =>
    rw [gamma_succ,gamma_zero,zero_add]
    simp [gap,advance]
  | succ k ih =>
    rw [gamma_succ _ (k+1),ih,←Nat.add_assoc b (k+1) 1,gamma_succ _ (b+(k+1))]
    simp [gap,advance]
    ring

lemma gamma_advance_other {d e : ℕ} (h : e ≠ d) (b k : ℕ) (a : ℝ) (ω : Ω) :
    Γ e k (advance d a b ω) = Γ e k ω := by
  simp [Γ,gap,advance,h]

end CliqueSubdivisions.Arrival.Exponential
