module

public import MayerRatios.SlitAxis

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

/-- A repulsion of range at most six. -/
structure Law (f : Space 1 → ℝ) : Prop extends Repulsive f where
  far : ∀ x : Space 1, 6 ≤ |x 0| → f x = 0

def gap (f : Space 1 → ℝ) (y : ℝ) := 1 - f (fun _ => y)

def distance (b : ℝ) (f : Space 1 → ℝ) :=
  ∫ y : ℝ in Set.Icc 0 6, |f (fun _ => y) - shell b (fun _ => y)|

def short (f : Space 1 → ℝ) :=
  ∫ y : ℝ in Set.Icc 0 3, gap f y

/-- A state records the product of the weights imposed by all particles on the left. -/
structure State (f : Space 1 → ℝ) (p : ℝ → ℝ) : Prop where
  meas : Measurable p
  bounds : ∀ y : ℝ, 0 ≤ y → p y ∈ Set.Icc 0 (gap f y)
  far : ∀ y : ℝ, 6 ≤ y → p y = 1

def Regular (f : Space 1 → ℝ) (p : ℝ → ℝ) := ∀ y : ℝ, 3 ≤ y → p y = gap f y

/-- The state at a new particle, evaluated at distances to its right. -/
def place (f : Space 1 → ℝ) (p : ℝ → ℝ) (y t : ℝ) := gap f t * p (y + max t 0)

/-- Ordered gap integral for n additional particles at positive real Laplace parameter r. -/
def walk (f : Space 1 → ℝ) (r : ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, _ => 1
  | n+1, p => ∫ y : ℝ in Set.Ici 0, Real.exp (-r*y) * p y * walk f r n (place f p y)

/-- Equation `eq:memory`. The iterates of the operator after subtracting its constant part. -/
def corr (f : Space 1 → ℝ) (s : ℂ) : ℕ → (ℝ → ℝ) → ℂ
  | 0, p => ∫ y : ℝ in Set.Icc 0 6, Complex.exp (-s*y) * (1 - (p y : ℂ))
  | n+1, p => ∫ y : ℝ in Set.Icc 0 6, Complex.exp (-s*y) * p y *
      (corr f s n (place f p y) - corr f s n (gap f))

def kernel (f : Space 1 → ℝ) (s z : ℂ) :=
  1 - s * ∑' n, corr f s n (gap f) * z^n

/-- Normal convergence in `eq:softlaw` on a fixed polydisk. -/
structure Control (b M ε : ℝ) (f : Space 1 → ℝ) : Prop where
  series : ∀ s z : ℂ, ‖s‖ ≤ M → ‖z‖ ≤ M →
    Summable (fun n => corr f s n (gap f) * z^n)
  along : ∀ (h : ℂ → ℂ) (s : ℂ), ‖s‖ ≤ M → ‖h s‖ ≤ M →
    AnalyticAt ℂ h s → AnalyticAt ℂ (fun t => kernel f t (h t)) s
  right : ∀ s z : ℂ, ‖s‖ ≤ M → ‖z‖ ≤ M → AnalyticAt ℂ (kernel f s) z
  close : ∀ s z : ℂ, ‖s‖ ≤ M → ‖z‖ ≤ M → ‖kernel f s z - factor b s‖ ≤ ε
  real : ∀ x y : ℝ, |x| ≤ M → |y| ≤ M → (kernel f x y).im = 0

lemma gap_mem (hf : Law f) (y : ℝ) : gap f y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (hf.le_one _),sub_le_self _ (hf.nonneg _)⟩

lemma gap_meas (hf : Law f) : Measurable (gap f) :=
  measurable_const.sub (hf.meas.comp (Measurable.of_eval fun _ => measurable_id))

lemma gap_far (hf : Law f) {y : ℝ} (hy : 6 ≤ y) : gap f y = 1 := by
  rw [gap,hf.far _ (hy.trans (le_abs_self y)),sub_zero]

lemma gap_state (hf : Law f) : State f (gap f) :=
  ⟨gap_meas hf,fun y _ => ⟨(gap_mem hf y).1,le_rfl⟩,fun _ => gap_far hf⟩

lemma State.le (hp : State f p) (hf : Law f) {y : ℝ} (hy : 0 ≤ y) : p y ≤ 1 :=
  ((hp.bounds y hy).2).trans (gap_mem hf y).2

lemma State.next (hp : State f p) (hf : Law f) {y : ℝ} (hy : 0 ≤ y) : State f (place f p y) := by
  refine ⟨(gap_meas hf).mul (hp.meas.comp
    (measurable_const.add (measurable_id.max measurable_const))),?_,?_⟩
  · intro t ht
    have h := add_nonneg hy (le_max_right t 0)
    exact ⟨mul_nonneg (gap_mem hf t).1 (hp.bounds _ h).1,
      mul_le_of_le_one_right (gap_mem hf t).1 (hp.le hf h)⟩
  intro t ht
  rw [place,hp.far _ (by linarith [le_max_left t (0:ℝ)]),gap_far hf ht,mul_one]

lemma State.reset (hp : State f p) {y : ℝ} (hy : 6 ≤ y) : place f p y = gap f := by
  funext t
  rw [place,hp.far _ (by linarith [le_max_right t (0:ℝ)]),mul_one]

lemma State.long (hp : State f p) {y : ℝ} (hy : 3 ≤ y) : Regular f (place f p y) := by
  intro t ht
  rw [place,hp.far _ (by linarith [le_max_left t (0:ℝ)]),mul_one]

lemma Regular.same (hp : Regular f p) {y : ℝ} (hy : 3 ≤ y) : place f p y = place f (gap f) y := by
  funext t
  rw [place,hp _ (by linarith [le_max_right t (0:ℝ)])]
  rfl

end
end MayerRatios.Soft
