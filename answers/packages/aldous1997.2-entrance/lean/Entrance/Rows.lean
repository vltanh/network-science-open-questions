module

public import Entrance.Driver
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace ProfileLaw

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ}

def marginal (r : ℝ) := if 0 < r then expMeasure r else Measure.dirac (0:ℝ)

instance (r : ℝ) : IsProbabilityMeasure (marginal r) := by
  unfold marginal
  split
  · exact isProbabilityMeasure_expMeasure ‹0 < r›
  · infer_instance

def product (μ : Measure Ω) (c : ℕ → ℝ) :=
  μ.prod (Measure.infinitePi (fun i => marginal (c i)))

instance (c : ℕ → ℝ) : IsProbabilityMeasure (product μ c) := by
  unfold product
  infer_instance

theorem coord_law (c : ℕ → ℝ) (i : ℕ) :
    (product μ c).map (fun ω => ω.2 i) = marginal (c i) := by
  have he : (product μ c).map Prod.snd = Measure.infinitePi (fun j => marginal (c j)) :=
    measurePreserving_snd.map_eq
  rw [← Measure.infinitePi_map_eval (fun j => marginal (c j)) i, ← he,
    Measure.map_map (measurable_pi_apply _) measurable_snd]
  rfl

theorem lift_driver (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℕ → ℝ)
    (hm : Measurable B) (hc : ∀ ω, Continuous (B ω))
    (hb : IsPreBrownianReal (fun u ω => B ω u) μ) :
    DriverLaw (product μ c) (fun ω => B ω.1) Prod.snd c where
  measurableB := hm.comp measurable_fst
  continuousB ω := hc ω.1
  brownian := ⟨fun I => (hb.hasLaw I).comp measurePreserving_fst.hasLaw⟩
  measurableT := measurable_snd
  survival i hi u hu := by
    have he := coord_law (μ := μ) c i
    rw [marginal, ite_eq_left hi] at he
    have he' := real_map (μ := product μ c) (f := fun ω => ω.2 i) measurable_snd.eval
      (measurableSet_Ioi (a := u))
    change _ = (product μ c).real {ω | u < ω.2 i} at he'
    rw [← he', he]
    let : IsProbabilityMeasure (expMeasure (c i)) := isProbabilityMeasure_expMeasure hi
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
      cdf_expMeasure_eq hi, ite_eq_left hu]
    ring_nf
  clocks := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map
      (X := fun (i : ℕ) (ω : Ω × (ℕ → ℝ)) => ω.2 i) (fun _ => measurable_snd.eval)).mpr ?_
    simp_rw [coord_law]
    exact measurePreserving_snd.map_eq
  independent := indepFun_prod hm measurable_id

omit [IsProbabilityMeasure μ] in
theorem first_coord_event (c : ℕ → ℝ) (E : Set Ω) :
    (product μ c).real (Prod.fst ⁻¹' E) = μ.real E := by
  have he : (Prod.fst ⁻¹' E : Set (Ω × (ℕ → ℝ))) = E ×ˢ Set.univ := by ext; simp
  rw [he, measureReal_def, product, Measure.prod_prod, measure_univ, mul_one]
  rfl

omit [IsProbabilityMeasure μ] in
theorem lift_crossings {s t p₁ : ℝ} (h : WienerCrossings μ B s t p₁) (c : ℕ → ℝ) :
    WienerCrossings (product μ c) (fun ω => B ω.1) s t p₁ where
  reflection a := by
    have he : (fun u => (product μ c).real
        {ω | s ≤ peak (basePath (fun z => B z.1) a) u ω}) =
        fun u => μ.real {ω | s ≤ peak (basePath B a) u ω} :=
      funext fun u => first_coord_event c {ω | s ≤ peak (basePath B a) u ω}
    rw [he]
    refine ⟨(h.reflection a).1, fun ε hε => ?_⟩
    have he' : (fun u => (product μ c).real
        {ω | s + ε*u < peak (basePath (fun z => B z.1) a) u ω}) =
        fun u => μ.real {ω | s + ε*u < peak (basePath B a) u ω} :=
      funext fun u => first_coord_event c {ω | s + ε*u < peak (basePath B a) u ω}
    rw [he']
    exact (h.reflection a).2 _ hε
  reference := (first_coord_event c {ω | s ≤ peak (basePath B t) 1 ω}).trans h.reference
  support r ε hε := (h.support r ε hε).trans_eq (first_coord_event c (tube B t r ε)).symm

def weight (A : GraphArray) (n i : ℕ) := A.q n * ranked (A.x n) i

def linear (A : GraphArray) (n : ℕ) := residualDrift (A.x n) (A.q n)

def cubic (A : GraphArray) (n : ℕ) := scaledCubic (A.x n) (A.q n)

theorem weight_nonneg (A : GraphArray) (n i : ℕ) : 0 ≤ weight A n i := by
  refine mul_nonneg (A.rate n).le ?_
  unfold ranked
  split
  · exact (A.pos _ _).le
  · exact le_rfl

theorem weight_finite (A : GraphArray) (n i : ℕ) (hi : A.N n ≤ i) : weight A n i = 0 := by
  simp [weight, ranked, not_lt.mpr hi]

theorem weight_sorted (A : GraphArray) (n : ℕ) : Antitone (weight A n) := by
  intro i j hij
  by_cases hj : j < A.N n
  · have hi := hij.trans_lt hj
    refine mul_le_mul_of_nonneg_left ?_ (A.rate n).le
    rw [ranked, dite_eq_left hj, ranked, dite_eq_left hi]
    exact Tuple.antitone_sortDesc _ (Fin.le_def.mpr hij)
  · rw [weight_finite A n j (le_of_not_gt hj)]
    exact weight_nonneg _ _ _

theorem weight_moment (A : GraphArray) (n p : ℕ) :
    ∑ i ∈ range (A.N n), weight A n i ^ p = A.q n ^ p * moment p (A.x n) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => weight A n i ^ p)]
  simp only [weight, ranked, Fin.isLt, dite_true, Fin.eta, mul_pow, ← mul_sum]
  exact congrArg (_ * ·) (Equiv.sum_comp (Tuple.sortDesc (A.x n)) (fun i => A.x n i ^ p))

theorem driver_weight (A : GraphArray) (n : ℕ) (h : DriverLaw μ B T c) :
    DriverLaw (product μ (weight A n)) (fun ω => B ω.1) Prod.snd (weight A n) :=
  lift_driver μ _ h.measurableB h.continuousB h.brownian

def place (A : GraphArray) (n : ℕ) (i : Fin (A.N n)) :=
  ((Tuple.sortDesc (A.x n)).symm i).val

theorem place_injective (A : GraphArray) (n : ℕ) : Function.Injective (place A n) :=
  Fin.val_injective.comp (Tuple.sortDesc (A.x n)).symm.injective

theorem weight_place (A : GraphArray) (n : ℕ) (i : Fin (A.N n)) :
    weight A n (place A n i) = A.q n * A.x n i := by
  simp [weight, place, ranked]

def orderClocks (A : GraphArray) (n : ℕ) (z : Ω × (ℕ → ℝ)) (i : Fin (A.N n)) :=
  z.2 (place A n i)

theorem place_map (A : GraphArray) (n : ℕ) (h : DriverLaw μ B T c) :
    (product μ (weight A n)).map (orderClocks A n) =
      Measure.pi (fun i => expMeasure (A.q n * A.x n i)) := by
  have hi := (driver_weight A n h).clocks.precomp (place_injective A n)
  have he := hi.map_fun_eq_pi_map (fun _ => measurable_snd.eval.aemeasurable)
  unfold orderClocks
  rw [he]
  refine congrArg Measure.pi (funext fun i => ?_)
  rw [coord_law, weight_place, marginal, ite_eq_left (mul_pos (A.rate n) (A.pos n i))]

def rowPath (A : GraphArray) (B : Ω → ℝ → ℝ) (n : ℕ) :=
  height (fun (z : Ω × (ℕ → ℝ)) => B z.1) (jumpPrefix (weight A n) Prod.snd (A.N n))
    (linear A n) 0

omit [MeasurableSpace Ω] in
theorem row_identity (A : GraphArray) (B : Ω → ℝ → ℝ) (n : ℕ) (z : Ω × (ℕ → ℝ)) (w : ℝ) :
    rowPath A B n z w = -exploration (A.x n) (A.q n) (orderClocks A n z) w := by
  let y := weight A n
  have hw : work (fun i => A.q n * A.x n i) (orderClocks A n z) w =
      ∑ i ∈ range (A.N n), y i * (if z.2 i ≤ w then 1 else 0) := by
    rw [work, marked, sum_filter, ← Fin.sum_univ_eq_sum_range
      (fun i => y i * (if z.2 i ≤ w then (1:ℝ) else 0))]
    refine Fintype.sum_equiv (Tuple.sortDesc (A.x n)).symm _ _ fun i => ?_
    change (if orderClocks A n z i ≤ w then A.q n * A.x n i else 0) =
      weight A n (place A n i) * _
    rw [weight_place, mul_ite, mul_one, mul_zero]
    rfl
  have hj : jumpPrefix y Prod.snd (A.N n) z w =
      (∑ i ∈ range (A.N n), y i * (if z.2 i ≤ w then 1 else 0)) -
      (A.q n ^ 2 * moment 2 (A.x n))*w := by
    rw [← weight_moment, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold y
    ring
  unfold rowPath height exploration
  rw [hw, hj, Real.sqrt_zero]
  unfold linear residualDrift
  ring

theorem raw_measurable (A : GraphArray) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Measurable (fun a => crossing (A.x n) (A.q n) a u) := by
  let g := fun a w => -exploration (A.x n) (A.q n) a w
  change Measurable (peak g u)
  refine Driver.measurable_peak hu ?_ ?_ ?_
  · intro a
    refine ⟨A.q n*u, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have h₀ : 0 ≤ work (fun i => A.q n * A.x n i) a w :=
      sum_nonneg fun _ _ => (mul_pos (A.rate n) (A.pos n _)).le
    unfold g exploration
    linarith [mul_le_mul_of_nonneg_left hw.2 (A.rate n).le]
  · intro w _
    exact ((Fluctuation.measurable_work _ (a := id) (fun i => measurable_pi_apply i)
      measurable_const).sub measurable_const).neg
  · intro a w _
    have hr (i : Fin (A.N n)) :
        ContinuousWithinAt (fun v => if a i ≤ v then A.q n * A.x n i else 0) (Set.Ici w) w := by
      by_cases hi : a i ≤ w
      · exact (continuousWithinAt_const (b := A.q n * A.x n i)).congr
          (fun v hv => ite_eq_left (hi.trans hv)) (ite_eq_left hi)
      · refine (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq_of_mem ?_ le_rfl
        filter_upwards [(eventually_lt_nhds (lt_of_not_ge hi)).filter_mono nhdsWithin_le_nhds]
          with v hv
        exact ite_eq_right (not_le.mpr hv)
    have hr' : ContinuousWithinAt (work (fun i => A.q n * A.x n i) a) (Set.Ici w) w := by
      unfold ContinuousWithinAt work marked
      simp_rw [sum_filter]
      exact tendsto_finsetSum univ fun i _ => hr i
    exact (hr'.sub (continuousWithinAt_const.mul continuousWithinAt_id)).neg

theorem row_map (A : GraphArray) (n : ℕ) (h : DriverLaw μ B T c)
    {u : ℝ} (hu : 0 ≤ u) :
    A.supremumLaw n u = (product μ (weight A n)).map (peak (rowPath A B n) u) := by
  unfold GraphArray.supremumLaw
  rw [← place_map A n h, Measure.map_map (raw_measurable A n hu)
    (show Measurable (orderClocks A n : Ω × (ℕ → ℝ) → _) from
      Measurable.of_eval fun _ => measurable_snd.eval)]
  refine congrArg (fun f => Measure.map f _) (funext fun z => ?_)
  have he : rowPath A B n z = fun w => -exploration (A.x n) (A.q n) (orderClocks A n z) w :=
    funext (row_identity A B n z)
  rw [peak, he]
  rfl

end ProfileLaw

end Entrance
