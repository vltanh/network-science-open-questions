module

public import Entrance.InverseFDD
public import Entrance.Criteria

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

namespace Inverse

open ProfileLaw

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m r k : ℕ} {s u h t : ℝ} {B : Ω → ℝ → ℝ} {A : GraphArray}
  {F : (Fin m → ℝ) → ℝ}

def reads (A : GraphArray) (s : Fin m → ℝ) (n : ℕ) (a : Fin (A.N n) → ℝ) :=
  fun i => reading (A.x n) (A.q n) a (s i)

def lifted (A : GraphArray) (s : Fin m → ℝ) (n : ℕ) (z : Ω × (ℕ → ℝ)) :=
  reads A s n (orderClocks A n z)

def target (B : Ω → ℝ → ℝ) (t : ℝ) (s : Fin m → ℝ) (ω : Ω) :=
  fun i => passage (basePath B t ω) (s i)

theorem reads_meas (A : GraphArray) (s : Fin m → ℝ) (n : ℕ) :
    Measurable (reads A s n) := by
  apply Measurable.of_eval
  intro i
  let y := fun i => A.q n * A.x n i
  have hm : ∀ j, Measurable (fun a => horizon y a (s i) (A.q n) j) := by
    intro j
    induction j with
    | zero => exact measurable_const
    | succ j ih =>
      exact (measurable_const.add (Fluctuation.measurable_work y (a := id)
        (fun a => measurable_pi_apply a) ih)).div_const _
  exact (hm _).sub measurable_const

theorem order_meas (A : GraphArray) (n : ℕ) :
    Measurable (orderClocks A n : Ω × (ℕ → ℝ) → _) :=
  Measurable.of_eval fun _ => measurable_snd.eval

theorem lifted_meas (A : GraphArray) (s : Fin m → ℝ) (n : ℕ) :
    Measurable (lifted (Ω := Ω) A s n) :=
  (reads_meas A s n).comp (order_meas A n)

omit [IsProbabilityMeasure μ] in
theorem target_meas (hB : Pure μ B) (t : ℝ) (s : Fin m → ℝ) : Measurable (target B t s) :=
  Measurable.of_eval fun i => inverse_meas hB t (s i)

omit [MeasurableSpace Ω] in
theorem lifted_nn (A : GraphArray) (s : Fin m → ℝ) (n : ℕ) (z : Ω × (ℕ → ℝ)) (i : Fin m) :
    0 ≤ lifted A s n z i := by
  let y := fun i => A.q n * A.x n i
  let a := orderClocks A n z
  let w := horizon y a (s i) (A.q n) (A.N n)
  have hw : 0 ≤ work y a w :=
    sum_nonneg fun j _ => (mul_pos (A.rate n) (A.pos n j)).le
  change 0 ≤ (s i + work y a w)/A.q n - s i/A.q n
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right (le_add_of_nonneg_right hw) (A.rate n).le)

theorem ties (hB : Pure μ B) (A : GraphArray) (n : ℕ) (s : ℝ) :
    ∀ᵐ z ∂product μ (weight A n), avoidsEnds (A.x n) (A.q n) s (orderClocks A n z) := by
  apply ae_of_ae_map (order_meas A n).aemeasurable (p := avoidsEnds (A.x n) (A.q n) s)
  rw [place_map A n hB]
  exact Fluctuation.service_ties_null (A.pos n) (A.rate n) s

omit [MeasurableSpace Ω] in
theorem path_eq (A : GraphArray) (B : Ω → ℝ → ℝ) (n : ℕ) (z : Ω × (ℕ → ℝ)) (u : ℝ) :
    peak (rowPath A B n) u z = crossing (A.x n) (A.q n) (orderClocks A n z) u := by
  have he : rowPath A B n z = fun w => -exploration (A.x n) (A.q n) (orderClocks A n z) w :=
    funext (row_identity A B n z)
  rw [peak,he]
  rfl

theorem lifted_cdf (hB : Pure μ B) (A : GraphArray) (n : ℕ) (s : Fin m → ℝ)
    (i : Fin m) (hs : 0 < s i) (hu : 0 < u) :
    (product μ (weight A n)).real {z | lifted A s n z i ≤ u} = A.observation (s i) n u := by
  let q := A.q n
  have hv : 0 < u + s i/q := add_pos hu (div_pos hs (A.rate n))
  have hm : Measurable (peak (rowPath A B n) (u+s i/q)) :=
    Driver.prefix_measurable (driver_weight A n hB) (weight_nonneg A n) hv.le _ _ _
  have he := (supremumCDF A n _ _ hs hv).2
  unfold q at he
  rw [add_sub_cancel_right, row_map A n hB hv.le,real_map hm measurableSet_Ici] at he
  rw [← he]
  apply measureReal_congr
  filter_upwards [ties hB A n (s i)] with z hz
  change stopTime _ _ _ _ - _ ≤ _ ↔ _ ≤ peak _ _ _
  rw [path_eq,(queueCrossing _ _ _ _ _ (fun j => (A.pos n j).le)
    (A.rate n) hs hz).2 _ hv,sub_le_iff_le_add]

theorem target_cdf (hB : Pure μ B) (t : ℝ) (s : Fin m → ℝ) (i : Fin m)
    (hu : 0 < u) :
    μ.real {ω | target B t s ω i ≤ u} =
      μ.real {ω | s i ≤ peak (basePath B t) u ω} := by
  apply measureReal_congr
  filter_upwards [(regularBase Ω μ B hB.measurableB hB.continuousB hB.brownian t).1]
    with ω hω
  exact passage_iff hω.1.cont hω.1.grows (s i) hu.le

theorem reading_tails (hB : Pure μ B) (ha : Scaling A t) {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) :
    Tails (fun n => product μ (weight A n)) (lifted A s) μ (target B t s) := by
  intro i u hu
  have ht := (markedCriterion A Ω μ B hB.measurableB hB.continuousB hB.brownian
    (s i) t (hs i)).mpr ha u hu
  have he {Λ : Type} [MeasurableSpace Λ] {P : Measure Λ} [IsProbabilityMeasure P]
      {X : Λ → ℝ} (hx : Measurable X) :
      P.real {ω | u < X ω} = 1 - P.real {ω | X ω ≤ u} := by
    rw [show {ω | u < X ω} = {ω | X ω ≤ u}ᶜ by ext; simp]
    exact probReal_compl_eq_one_sub (measurableSet_le hx measurable_const)
  simp_rw [he (lifted_meas A s _).eval,he (target_meas hB t s).eval,
    lifted_cdf hB _ _ s i (hs i) hu,target_cdf hB t s i hu]
  exact ht.const_sub 1

omit [MeasurableSpace Ω] in
theorem late_gate (A : GraphArray) (B : Ω → ℝ → ℝ) (n : ℕ) (z : Ω × (ℕ → ℝ))
    (s : Fin m → ℝ) (i : Fin m) (hs : 0 < s i)
    (hz : avoidsEnds (A.x n) (A.q n) (s i) (orderClocks A n z)) (hu : 0 < u) (k : ℕ) :
    bit u (lifted A s n z i) ≤ gate k (s i)
      (grid ((k+1)^2) (mesh u (k+1)) (rowPath A B n z)) := by
  unfold bit
  split
  · next hw =>
    have hl : u < stopTime (A.x n) (A.q n) (s i) (orderClocks A n z) :=
      hw.trans_le (sub_le_self _ (div_pos hs (A.rate n)).le)
    have hq := (queueCrossing _ _ _ _ _ (fun j => (A.pos n j).le)
      (A.rate n) hs hz).2 u hu
    have hc := lt_of_not_ge (mt hq.mp hl.not_ge)
    have he : grid ((k+1)^2) (mesh u (k+1)) (rowPath A B n z) ≤ s i := by
      refine grid_le _ _ fun j hj => ?_
      rw [row_identity]
      have htime := grid_time (mesh_pos hu (Nat.succ_pos k)).le
        (mesh_end (Nat.succ_pos k) u) hj
      exact ((crossing_isLUB (a := orderClocks A n z) (fun j => (A.pos n j).le)
        (A.rate n) hu.le).1 ⟨_,htime,rfl⟩).trans hc.le
    exact (gate_one k he).ge
  · exact (gate_range ..).1

theorem row_order (hB : Pure μ B) (A : GraphArray) (r : ℕ) (hh : 0 < h)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (k n : ℕ) :
    ∀ᵐ z ∂product μ (weight A n), ∀ i,
      clipped r h (lifted A s n z) i ≤ monitors r h k s (rowPath A B n z) i := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [ties hB A n (s i)] with z hz
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum (fun j _ => late_gate A B n z s i (hs i) hz (u := time h j)
      (by unfold time; positivity) k)) hh.le

theorem raw_integral (hB : Pure μ B) (A : GraphArray) (n : ℕ) (s : Fin m → ℝ)
    (hf : Continuous F) :
    (∫ a, F (reads A s n a) ∂Fluctuation.clocks (fun i => A.q n * A.x n i)) =
      ∫ z, F (lifted A s n z) ∂product μ (weight A n) := by
  rw [← show (product μ (weight A n)).map (orderClocks A n) =
    Fluctuation.clocks (fun i => A.q n * A.x n i) from place_map A n hB]
  exact integral_map (order_meas A n).aemeasurable
    (hf.measurable.comp (reads_meas A s n)).aestronglyMeasurable

end Inverse

end Forward
end Entrance
