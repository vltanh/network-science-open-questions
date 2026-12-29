module

public import FiberBound.Edges
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory

variable {A H : Type}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
section
variable {V : Type}
variable {C : Ω → V → Finset V}

def readable (C : Ω → V → Finset V) : Prop :=
  ∀ v, ∀ B : Set (Finset V), MeasurableSet {ω | C ω v ∈ B}

lemma readable.meas (hr : readable C) (v : V) (f : Finset V → ℝ) :
    Measurable fun ω => f (C ω v) :=
  fun B _ => hr v (f ⁻¹' B)

lemma readable.int (hr : readable C) (v : V) (f : Finset V → ℝ)
    (b : ℝ) (h : ∀ ω, ‖f (C ω v)‖ ≤ b) : Integrable (fun ω => f (C ω v)) μ :=
  Integrable.of_bound (hr.meas _ _).aestronglyMeasurable b (.of_forall h)

lemma cells.mem_iff {c : V → Finset V} (hc : cells c) (v w : V) :
    w ∈ c v ↔ v ∈ c w := by
  constructor
  · intro h; rw [hc.2 _ _ h]; exact hc.1 _
  · intro h; rw [hc.2 _ _ h]; exact hc.1 _

lemma cells.card_pos {c : V → Finset V} (hc : cells c) (v : V) :
    (0 : ℝ) < (c v).card := by
  exact_mod_cast Finset.card_pos.mpr ⟨v,hc.1 _⟩

/-- Send a value to each vertex of a cell, with normalization by the cell size. -/
def share (f : Finset V → V → ℝ) (K : Finset V)
    (w : V) : ℝ := if w ∈ K then f K w / K.card else 0

def meanCell (f : Finset V → V → ℝ) (K : Finset V) : ℝ :=
  (∑ w ∈ K, f K w) / K.card

lemma share_sum (f : Finset V → V → ℝ) (K : Finset V) :
    HasSum (share f K) (meanCell f K) := by
  have he : ∑ w ∈ K, share f K w = meanCell f K := by
    rw [meanCell, sum_div]
    exact sum_congr rfl fun w hw => by simp [share, hw]
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero fun w hw => by simp [share,hw]

lemma mean_const {K : Finset V} (a : ℝ) (hK : 0 < (K.card : ℝ)) :
    meanCell (fun _ _ => a) K = a := by
  rw [meanCell,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hK.ne']

lemma expected_share [Countable V] (hc : ∀ ω, cells (C ω)) (hr : readable C) (v : V)
    (f : Finset V → V → ℝ)
    (b : ℝ) (hb : ∀ ω w, w ∈ C ω v → ‖f (C ω v) w‖ ≤ b) :
    HasSum (fun w => ∫ ω, share f (C ω v) w ∂μ)
      (∫ ω, meanCell f (C ω v) ∂μ) := by
  let B := fun (_ : Finset V) (_ : V) => b
  refine hasSum_integral_of_dominated_convergence (fun w ω => share B (C ω v) w)
    (fun w => (hr.meas v (fun K => share f K w)).aestronglyMeasurable)
    (fun w => .of_forall fun ω => ?_) (.of_forall fun ω => (share_sum B (C ω v)).summable)
    ?_ (.of_forall fun ω => share_sum f (C ω v))
  · by_cases hw : w ∈ C ω v
    · simp only [share, hw, ite_true, norm_div, Real.norm_natCast, B]
      exact div_le_div_of_nonneg_right (hb ω w hw) (Nat.cast_nonneg _)
    · simp [share,hw]
  · have e : (fun ω => ∑' w, share B (C ω v) w) = fun _ : Ω => b := by
      funext ω
      exact (share_sum B _).tsum_eq.trans (mean_const b ((hc ω).card_pos v))
    rw [e]
    exact integrable_const _

lemma mean_bounded (f : Finset V → V → ℝ)
    (m : ℝ) (hf : ∀ K v, v ∈ K → ‖f K v‖ ≤ m)
    {K : Finset V} (hK : 0 < (K.card : ℝ)) :
    ‖meanCell f K‖ ≤ m := by
  rw [meanCell,norm_div,Real.norm_natCast,div_le_iff₀ hK]
  calc
    _ ≤ ∑ v ∈ K, ‖f K v‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ K, m := sum_le_sum fun v hv => hf K v hv
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

end

variable {C : Ω → A × H → Finset (A × H)}

def stable [Group A] (μ : Measure Ω) (C : Ω → A × H → Finset (A × H)) : Prop :=
  ∀ x : A, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
    ∀ ω v, C (τ ω) (shift x v) = (C ω v).map (shift x).toEmbedding

omit [IsProbabilityMeasure μ] in
lemma expected_reverse [Group A] (hc : ∀ ω, cells (C ω)) (hs : stable μ C)
    (f : Finset (A × H) → A × H → ℝ)
    (he : ∀ x K v, f (K.map (shift x).toEmbedding) (shift x v) = f K v)
    (a b : H) (x : A) :
    (∫ ω, share (fun K _ => f K (1,a)) (C ω (1,a)) (x,b) ∂μ) =
    (∫ ω, share f (C ω (1,b)) (x⁻¹,a) ∂μ) := by
  obtain ⟨τ,hτ,h⟩ := hs x⁻¹
  rw [← hτ.integral_comp' (fun ω => share f (C ω (1,b)) (x⁻¹,a))]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have ha : shift x⁻¹ (1,a) = (x⁻¹,a) := by simp
  have hb : shift x⁻¹ (x,b) = (1,b) := by simp
  dsimp only
  rw [← hb, ← ha, h, share, share, he, card_map]
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  by_cases hx : (x,b) ∈ C ω (1,a)
  · rw [ite_eq_left hx, ite_eq_left (((hc ω).mem_iff _ _).mp hx), (hc ω).2 _ _ hx]
  · rw [ite_eq_right hx, ite_eq_right (mt ((hc ω).mem_iff _ _).mpr hx)]

omit [IsProbabilityMeasure μ] in
lemma rows [Fintype H] {f : A × H → ℝ} {d : ℝ} (hf : HasSum f d) :
    d = ∑ b : H, ∑' x : A, f (x,b) := by
  let e := Equiv.prodComm H (A)
  have hf' := (e.hasSum_iff.mpr hf).summable.tsum_prod
  exact ((e.hasSum_iff.mpr hf).tsum_eq.symm.trans hf').trans (tsum_fintype _)

/-- Expected total in a fiber equals the sum of the mean values in its cells. -/
lemma average_fiber [Group A] [Countable A] [Fintype H] (hc : ∀ ω, cells (C ω)) (hr : readable C) (hs : stable μ C)
    (f : Finset (A × H) → A × H → ℝ)
    (he : ∀ x K v, f (K.map (shift x).toEmbedding) (shift x v) = f K v)
    (m : ℝ) (hf : ∀ K v, v ∈ K → ‖f K v‖ ≤ m) :
    (∑ a : H, ∫ ω, f (C ω (1,a)) (1,a) ∂μ) =
      ∑ a : H, ∫ ω, meanCell f (C ω (1,a)) ∂μ := by
  have ho (a : H) := rows (expected_share (μ := μ) hc hr (1,a)
    (fun K _ => f K (1,a)) m (fun ω _ _ => hf _ _ ((hc ω).1 _)))
  have hi (a : H) := rows (expected_share (μ := μ) hc hr (1,a)
    f m (fun _ w hw => hf _ w hw))
  have ho' (a : H) (ω : Ω) :
      meanCell (fun K _ => f K (1,a)) (C ω (1,a)) = f (C ω (1,a)) (1,a) := by
    unfold meanCell
    rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ ((hc ω).card_pos _).ne']
  simp_rw [ho'] at ho
  simp_rw [hi, ho]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [← (Equiv.inv (A)).tsum_eq (fun x => ∫ ω, share f (C ω (1,b)) (x,a) ∂μ)]
  exact tsum_congr (expected_reverse hc hs f he a b)

lemma positive_fiber [Group A] [Countable A] [Fintype H] [Nonempty H]
    (hc : ∀ ω, cells (C ω)) (hr : readable C) (hs : stable μ C)
    (f : Finset (A × H) → A × H → ℝ)
    (he : ∀ x K v, f (K.map (shift x).toEmbedding) (shift x v) = f K v)
    (m : ℝ) (hf : ∀ K v, v ∈ K → ‖f K v‖ ≤ m)
    (hp : ∀ K : Finset (A × H), K.Nonempty → 0 < ∑ v ∈ K, f K v) :
    0 < ∑ a : H, ∫ ω, f (C ω (1,a)) (1,a) ∂μ := by
  rw [average_fiber hc hr hs f he m hf]
  refine sum_pos (fun a _ => ?_) univ_nonempty
  have hpos (ω : Ω) : 0 < meanCell f (C ω (1,a)) :=
    div_pos (hp _ ⟨_, (hc ω).1 _⟩) ((hc ω).card_pos _)
  have hi := hr.int (μ := μ) (1,a) (meanCell f) m
    (fun ω => mean_bounded f m hf ((hc ω).card_pos _))
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hpos ω).le) hi]
  have hus : Function.support (fun ω => meanCell f (C ω (1,a))) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (hpos ω).ne'
  rw [hus,measure_univ]
  exact zero_lt_one

end FiberBound
