module

public import CriticalSlope.Tests

public section

open Real

namespace CriticalSlope

open MeasureTheory

/-- Marked Poisson cells. Each mark class has a common bound on resampling
at every location. The comparison tests can vary with the class. -/
structure Marked (R X A J : Type*) [Fintype R] [Fintype X] [DecidableEq R] [DecidableEq X]
    [MeasurableSpace A] [Fintype J] (T : ℕ) (t n m a K u v : ℝ) (whole : ℕ → ℝ) where
  ν : R × X → Measure A
  prob : ∀ i, IsProbabilityMeasure (ν i)
  F : Set (R × X → A)
  Q : J → Plan F T
  w : R → ℝ
  D : R → ℝ
  c : R → ℝ
  variance : v ≤ (Measure.pi ν).real F * (1 - (Measure.pi ν).real F)
  cost : ∀ r, ∑ j, ∑ x : X, (Measure.pi ν).real ((Q j).queried (r,x)) ≤
    Fintype.card J * (Fintype.card X * K * (u*n^(-a))) * w r
  pos : ∀ r, 0 ≤ D r
  drop : ∀ i : R × X, ((Measure.pi ν).prod (Measure.pi ν)).real (Drops F i) ≤ D i.1
  weight : ∀ r, 0 ≤ w r
  coeff : ∀ r, 0 ≤ c r
  tail : ∑ r, c r ≤ 1/2
  tests : ∀ r, w r ≤ K ∨ Covered ν F J T w (w r * D r) (c r)
  rate : Fintype.card X * (∑ r, D r) ≤ K * (m * law (diff whole) (m*t))

variable {R X A J : Type*} [Fintype R] [Fintype X] [DecidableEq R] [DecidableEq X]
    [MeasurableSpace A] [Fintype J] [Nonempty J] {T : ℕ} {t n m a K u v : ℝ}
    {whole : ℕ → ℝ}

theorem marked_response (P : Marked R X A J T t n m a K u v whole)
    (hn : 0 < n) (hk : 0 ≤ K) (hu : 0 ≤ u) :
    v ≤ 2*K^3 * (u*n^(-a)) * (m * law (diff whole) (m*t)) := by
  let _ := P.prob
  obtain ⟨j⟩ := ‹Nonempty J›
  have hF := (P.Q j).event
  have h := absorb P.ν hF P.pos P.drop P.weight hk P.coeff P.tail P.tests
  have cv (j : J) : v ≤ (Measure.pi P.ν).real (P.F ∩ P.F) -
      (Measure.pi P.ν).real P.F * (Measure.pi P.ν).real P.F := by
    rw [Set.inter_self]
    exact P.variance.trans_eq (by ring)
  have z := test_bound P.ν (fun _ => P.F) P.Q hF cv P.pos P.drop P.cost
  calc
    v ≤ _ := z.trans (mul_le_mul_of_nonneg_left h (by positivity))
    _ = 2*K^2 * (u*n^(-a)) * (Fintype.card X * ∑ r, P.D r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left P.rate (show 0 ≤ 2*K^2 * (u*n^(-a)) by positivity)
    _ = _ := by ring

/-- From the local tests, seam costs and the mean value theorem to a
strict power, with arbitrary finite classes of marks. -/
theorem marked_power {l h M : ℝ} (hh : l < h) (ha : 0 < a) (hn : 0 < n)
    (hk : 0 ≤ K) (hu : 0 ≤ u) (hv : 0 < v)
    (hw : ∀ k, whole k ∈ Set.Icc (0:ℝ) 1)
    (jump : law whole (m*h) - law whole (m*l) ≤ 1)
    (data : ∀ x ∈ Set.Ioo l h, Nonempty (Marked R X A J T x n m a K u v whole))
    (uniform : 2*K^3 ≤ v*M) (scale : 1 ≤ M*u*√n) :
    (h-l)^(1/(1+2*a)) ≤ M*u := by
  let f := fun x => law whole (m*x)
  let f' := fun x => m * law (diff whole) (m*x)
  have dr : ∀ x, HasDerivAt f (f' x) x := total_derivative hw m
  have cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (dr x).continuousAt
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope f f' hh cont.continuousOn
    (fun x _ => dr x)
  obtain ⟨P⟩ := data x hx
  have d : f' x ≤ 1 / (h-l) := by
    rw [eq]
    exact div_le_div_of_nonneg_right jump (sub_pos.mpr hh).le
  have g := (marked_response P hn hk hu).trans
    (mul_le_mul_of_nonneg_left d (by positivity))
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (sub_pos.mpr hh)] at g
  apply eliminate ha hn (sub_pos.mpr hh) _ scale
  apply le_of_mul_le_mul_left _ hv
  exact (g.trans (mul_le_mul_of_nonneg_right uniform (by positivity))).trans_eq (by ring)

end CriticalSlope
