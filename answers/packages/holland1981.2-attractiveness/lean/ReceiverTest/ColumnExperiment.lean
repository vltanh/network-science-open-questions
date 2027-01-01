module

public import ReceiverTest.ColumnIntegrals
public import ReceiverTest.CellCoupling
public import ReceiverTest.GraphMargins

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

open Matching

variable {n : ℕ}

structure Control (x : Fin n → ℝ) (b C r : ℝ) : Prop where
  hn : 0 < n
  hc : 1 ≤ C
  hb : 0 < b ∧ b ≤ C
  hx : ∀ i, 0 < x i ∧ x i ≤ C^2
  rate : ∀ i, x i ≤ C*((∑ j, x j)/n)
  hr : 1 ≤ r
  total : r^2 = ∑ i, x i

def rateFactor (C : ℝ) := 1+C^3
def budget (C : ℝ) := 2*Real.exp (rateFactor C)

def signal (x : Fin n → ℝ) (b : ℝ) (i j : Fin n) (ω : Draws n) :=
  arc (observation x b ω) i j

def center (x : Fin n → ℝ) (b : ℝ) (i j : Fin n) :=
  if i = j then 0 else arcProb (x i) (x j) b

def input (x : Fin n → ℝ) (b : ℝ) (i j : Fin n) (ω : Draws n) :=
  signal x b i j ω - center x b i j

def poissonInput (x : Fin n → ℝ) (i j : Fin n) (ω : Draws n) :=
  (counts ω (i,j) : ℝ) - x i

def summand (x : Fin n → ℝ) (b : ℝ) (j : Fin n) (s : Finset (Fin n))
    (i : Fin n) (ω : Draws n) :=
  if i ∈ s then input x b i j ω else poissonInput x i j ω

def mixed (x : Fin n → ℝ) (b : ℝ) (j : Fin n) (s t : Finset (Fin n))
    (ω : Draws n) := ∑ i ∈ t, summand x b j s i ω

lemma centered_eq (x : Fin n → ℝ) (b : ℝ) (i j : Fin n) (ω : Draws n) :
    centeredArc x b (observation x b ω) i j = input x b i j ω := by
  by_cases h : i = j <;> simp [centeredArc,center,input,signal,arc,h]

lemma binary (x : Fin n → ℝ) (b : ℝ) (i j : Fin n) (ω : Draws n) :
    signal x b i j ω = 0 ∨ signal x b i j ω = 1 :=
  Margins.bit _ _ _

lemma count_law (x : Fin n → ℝ) (b : ℝ) (i j : Fin n) :
    HasLaw (fun ω => counts ω (i,j)) (poissonMeasure (x i).toNNReal) (experiment x b) :=
  (measurePreserving_eval (fun e : Sites n => poissonMeasure (x e.1).toNNReal) (i,j)).hasLaw.comp
    (show HasLaw counts (matrixLaw x) (experiment x b) from
      ⟨(measurable_of_countable _).aemeasurable,counts_law x b⟩)

namespace Control

variable {x : Fin n → ℝ} {b C r : ℝ} (h : Control x b C r)

include h

lemma positive (i : Fin n) : 0 < x i ∧ 0 < b := ⟨(h.hx i).1,h.hb.1⟩

lemma rpos : 0 < r := zero_lt_one.trans_le h.hr

lemma dpos : 0 < ∑ i, x i := h.total ▸ sq_pos_of_pos h.rpos

lemma Cpos : 0 < C := zero_lt_one.trans_le h.hc

lemma factor : 1 ≤ rateFactor C := by
  have hc := h.Cpos
  exact le_add_of_nonneg_right (by positivity)

lemma center_bound (i j : Fin n) :
    0 ≤ center x b i j ∧ center x b i j ≤ 1 ∧ center x b i j ≤ rateFactor C * x i := by
  have hi := (h.hx i).1
  have hj := (h.hx j).1
  have hb := h.hb.1
  have hc := h.Cpos
  by_cases hij : i = j
  · simp only [center,ite_eq_left hij]
    exact ⟨le_rfl,zero_le_one,mul_nonneg (zero_le_one.trans h.factor) hi.le⟩
  rw [center,ite_eq_right hij,arcProb]
  have ht : 1 ≤ 1+x i+x j+b*x i*x j := by linarith [show 0 < b*x i*x j by positivity]
  refine ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith),?_⟩
  apply le_trans (div_le_self (by positivity) ht)
  unfold rateFactor
  have hh := mul_le_mul h.hb.2 (h.hx j).2 hj.le hc.le
  nlinarith [mul_le_mul_of_nonneg_right hh hi.le]

lemma signal_mean (i j : Fin n) :
    Integrable (signal x b i j) (experiment x b) ∧
      (∫ ω, signal x b i j ω ∂experiment x b) = center x b i j := by
  by_cases hij : i = j
  · subst j
    unfold signal
    simp [arc,center]
  let E := {w | observation x b w i j = true}
  have he := (Set.to_countable E).measurableSet
  have h₀ : signal x b i j = E.indicator (1 : Draws n → ℝ) := by
    funext ω
    simp [E,signal,arc,hij,Set.indicator]
  rw [h₀,integral_indicator_one he,center,ite_eq_right hij]
  exact ⟨(integrable_const 1).indicator he,cell_arc x b h.positive i j hij⟩

lemma centered_diff (i j : Fin n) :
    Integrable (fun ω => input x b i j ω - poissonInput x i j ω) (experiment x b) ∧
    (∫ ω, input x b i j ω - poissonInput x i j ω ∂experiment x b) = 0 := by
  obtain ⟨h₁,h₂⟩ := h.signal_mean i j
  obtain ⟨h₃,h₄⟩ := count_mean x b i j (h.hx i).1
  have ha : Integrable (input x b i j) (experiment x b) := h₁.sub (integrable_const _)
  have hb : Integrable (poissonInput x i j) (experiment x b) := h₃.sub (integrable_const _)
  refine ⟨ha.sub hb,?_⟩
  rw [integral_sub ha hb]
  unfold input poissonInput
  rw [integral_sub h₁ (integrable_const _),integral_sub h₃ (integrable_const _),h₂,h₄]
  simp

lemma summand_control (j : Fin n) (s : Finset (Fin n)) (i : Fin n) :
    mgfEstimate (experiment x b) (summand x b j s i) (rateFactor C * x i) := by
  by_cases hi : i ∈ s
  · have he : summand x b j s i = input x b i j := by funext; simp [summand,hi]
    rw [he]
    exact mgf_increase (bernoulli_bound _ _ (binary x b i j) (h.signal_mean i j).1
      (h.signal_mean i j).2) (h.center_bound i j).2.2
  have he : summand x b j s i = poissonInput x i j := by funext; simp [summand,hi]
  rw [he]
  exact mgf_increase (poisson_bound _ _ (h.hx i).1 (count_law x b i j))
    (le_mul_of_one_le_left (h.hx i).1.le h.factor)

end Control

end ColumnCenter

end ReceiverTest
