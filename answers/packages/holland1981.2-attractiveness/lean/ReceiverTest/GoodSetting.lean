module

public import ReceiverTest.DenseDefs

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

namespace Concentration

open Score

section Events

variable {Ω : Type} [MeasurableSpace Ω]

/-- The probability outside the given event is at most `r`. -/
def Likely (μ : Measure Ω) (r : ℝ) (p : Ω → Prop) : Prop := μ.real {ω | ¬ p ω} ≤ r

variable {P : Measure Ω} [IsProbabilityMeasure P] {r s : ℝ} {p q : Ω → Prop}

lemma Likely.mono (hp : Likely P r p) (h : ∀ ω, p ω → q ω) : Likely P r q :=
  (measureReal_mono (μ := P)
    (show {ω | ¬ q ω} ⊆ {ω | ¬ p ω} from fun ω => mt (h ω))).trans hp

omit [IsProbabilityMeasure P] in
lemma Likely.bound (hp : Likely P r p) (h : r ≤ s) : Likely P s p := le_trans hp h

lemma Likely.add (hp : Likely P r p) (hq : Likely P s q) :
    Likely P (r+s) (fun ω => p ω ∧ q ω) := by
  have he : {ω | ¬ (p ω ∧ q ω)} ⊆ {ω | ¬ p ω} ∪ {ω | ¬ q ω} := by
    intro ω h
    by_cases h' : p ω
    · exact Or.inr fun k => h ⟨h',k⟩
    · exact Or.inl h'
  exact (measureReal_mono (μ := P) he).trans ((measureReal_union_le _ _).trans (add_le_add hp hq))

lemma Likely.all {ι : Type} [Fintype ι] {g : ι → Ω → Prop}
    (hg : ∀ i, Likely P r (g i)) :
    Likely P (Fintype.card ι * r) (fun ω => ∀ i, g i ω) := by
  have he : {ω | ¬ ∀ i, g i ω} ⊆ ⋃ i, {ω | ¬ g i ω} := by
    intro ω h
    exact Set.mem_iUnion.mpr (not_forall.mp h)
  refine (measureReal_mono (μ := P) he).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  simpa using (sum_le_sum (s := univ) (f := fun i => P.real {ω | ¬ g i ω})
    (g := fun _ => r) (fun i _ => hg i))

end Events

def factor (C : ℝ) := 2 * (1 + C^3)
def leverage (c C : ℝ) := 16*K c C
def scale (c C : ℝ) :=
  1 + C + leverage c C + factor C + factor C / c + factor C * C^2

def cost (n : ℕ) := 2 / (n:ℝ)^3

variable {n : ℕ} {x : Fin n → ℝ} {b c C d : ℝ} {μ : Measure (Row n)}

def observed (e : Pair n) (ω : Row n) := draw ω.1 e

lemma measurable_observed (e : Pair n) : Measurable (observed e) :=
  measurable_of_countable _

/-- Uniform one-row assumptions for the concentration bounds. -/
structure Setting (x : Fin n → ℝ) (b c C d : ℝ) (μ : Measure (Row n)) : Prop where
  size : 4 ≤ n
  params : regular x b c C (d/n)
  degree : ∑ i, x i = d
  cutoff : Real.log n ^ 10 ≤ d
  large : scale c C + 3 ≤ Real.log n
  density : scale c C ^ 2 ≤ d
  indep : iIndepFun observed μ
  law : ∀ e s, μ.real {ω | observed e ω = s} = weight x b e s

lemma scale_bounds (hc : 0 < c) (hC : 1 ≤ C) :
    1 ≤ scale c C ∧ C ≤ scale c C ∧ leverage c C ≤ scale c C ∧ factor C ≤ scale c C ∧
      factor C / c ≤ scale c C ∧ factor C * C^2 ≤ scale c C := by
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hL : 0 < leverage c C := by unfold leverage K; positivity
  have hf : 0 < factor C := by unfold factor; positivity
  have h₁ : 0 < factor C/c := by positivity
  have h₂ : 0 < factor C*C^2 := by positivity
  unfold scale
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

namespace Setting

variable (H : Setting x b c C d μ)
include H

lemma npos : 0 < (n:ℝ) := by
  have hn := H.size
  exact_mod_cast (by omega : 0 < n)

lemma cpos : 0 < c := H.params.1

lemma Cpos : 0 < C := zero_lt_one.trans_le H.params.2.1

lemma Lpos : 0 < leverage c C := mul_pos (by norm_num) H.params.K_pos

lemma scale_one : 1 ≤ scale c C := (scale_bounds H.cpos H.params.2.1).1

lemma scale_C : C ≤ scale c C := (scale_bounds H.cpos H.params.2.1).2.1

lemma scale_L : leverage c C ≤ scale c C := (scale_bounds H.cpos H.params.2.1).2.2.1

lemma scale_factor : factor C ≤ scale c C := (scale_bounds H.cpos H.params.2.1).2.2.2.1

lemma scale_row : factor C / c ≤ scale c C := (scale_bounds H.cpos H.params.2.1).2.2.2.2.1

lemma scale_weight : factor C * C^2 ≤ scale c C := (scale_bounds H.cpos H.params.2.1).2.2.2.2.2

lemma dscale : scale c C ≤ d := by
  have h := H.scale_one
  nlinarith only [h,H.density]

lemma one_le_d : 1 ≤ d := H.scale_one.trans H.dscale

lemma dpos : 0 < d := zero_lt_one.trans_le H.one_le_d

lemma log_one : 1 ≤ Real.log n := by linarith only [H.large, H.scale_one]

lemma log_pos : 0 < Real.log n := zero_lt_one.trans_le H.log_one

lemma nq : (n:ℝ)*(d/n) = d := mul_div_cancel₀ _ H.npos.ne'

end Setting

end Concentration
end Dense
end ReceiverTest
