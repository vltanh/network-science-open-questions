module

public import Entrance.Curve

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u v z a : ℝ}

open Driver

theorem choose_band : ∃ K : ℝ, 1 ≤ K ∧ 4 * normalTail K < normalTail 1 := by
  obtain ⟨C,_,hC⟩ := terminalTest 1 (1/2) one_pos
  have hp : 0 < normalTail 1 := by
    have h₀ := lt_of_lt_of_le (Real.exp_pos _) (hC 1 le_rfl)
    norm_num at h₀
    exact h₀
  let d := (Real.sqrt (2*Real.pi))⁻¹
  have ht := millsLimit.eventually (gt_mem_nhds (lt_add_one d))
  obtain ⟨K,hK,h₁,h₂⟩ := (ht.and ((eventually_ge_atTop 1).and
    (eventually_gt_atTop (4*(d+1)/normalTail 1)))).exists
  refine ⟨K,h₁,?_⟩
  have h₃ := (div_lt_iff₀ hp).mp h₂
  have hn : 0 ≤ normalTail K := by rw [← standard_tail]; positivity
  have he : 1 ≤ Real.exp (K^2/2) := Real.one_le_exp_iff.mpr (by positivity)
  have h₄ := le_mul_of_one_le_right (mul_nonneg (by linarith : 0 ≤ K) hn) he
  change K * normalTail K * Real.exp (K^2/2) < d+1 at hK
  exact lt_of_mul_lt_mul_left (a := K) (by linarith) (by linarith)

/-- A step ending on the specified side and remaining in a wider band. -/
def step (d K e : ℝ) : Set (ℝ → ℝ) :=
  {b | Real.sqrt d < e*b d} \ gridAbove (fun b w => |b w|) (K*Real.sqrt d) d

theorem step_meas (d K e : ℝ) : MeasurableSet (step d K e) :=
  (measurableSet_lt measurable_const (measurable_const.mul (measurable_pi_apply d))).diff
    (measurable_grid (fun b w => |b w|) (fun w => by fun_prop) _ _)

theorem step_bound {d K e : ℝ} (hd : 0 < d) {b : ℝ → ℝ} (hc : Continuous b)
    (h : b ∈ step d K e) :
    Real.sqrt d < e*b d ∧ ∀ w ∈ Set.Icc (0:ℝ) d, |b w| ≤ K*Real.sqrt d := by
  refine ⟨h.1, fun w hw => le_of_not_gt fun hbad => h.2 ?_⟩
  exact (crosses_iff (X := fun _ : Unit => fun t => |b t|) (ω := ()) hd.le
    (fun _ _ => hc.abs.continuousWithinAt)).mp ⟨w,hw,hbad⟩

theorem zero_maximum [IsProbabilityMeasure μ] (h : DriverLaw μ B T c)
    {d K : ℝ} (hd : 0 < d) (hK : 1 ≤ K) :
    μ.real (crosses (line B 0) (K*Real.sqrt d) d) = 2*normalTail K := by
  have hs := Real.sqrt_pos.mpr hd
  rw [← peak_event hd.le (fun ω => line_bound h 0 ω d),
    line_strict h _ hd (mul_pos (by linarith) hs), reflected]
  simp [hs.ne', two_mul]

theorem step_pos [IsProbabilityMeasure μ] (h : DriverLaw μ B T c)
    {d K e : ℝ} (hd : 0 < d) (hK : 1 ≤ K) (hb : 4*normalTail K < normalTail 1)
    (he : e = 1 ∨ e = -1) :
    0 < μ.real (B ⁻¹' step d K e) := by
  have hs := Real.sqrt_pos.mpr hd
  have ht : μ.real {ω | Real.sqrt d < e*B ω d} = normalTail 1 := by
    rcases he with rfl | rfl
    · simpa [line,hs.ne'] using line_tail (neg_law h) 0 (Real.sqrt d) hd
    · simpa [line,hs.ne'] using line_tail h 0 (Real.sqrt d) hd
  let A := crosses (line B 0) (K*Real.sqrt d) d
  let D := crosses (line (fun ω w => -B ω w) 0) (K*Real.sqrt d) d
  have hsub : {ω | Real.sqrt d < e*B ω d} ⊆ (B ⁻¹' step d K e) ∪ (A ∪ D) := by
    intro ω hω
    by_cases bad : B ω ∈ gridAbove (fun b w => |b w|) (K*Real.sqrt d) d
    · right
      obtain ⟨q,hq⟩ := bad
      rcases lt_abs.mp hq with hn | hp
      · right
        exact ⟨_,sample_mem hd.le q, by simpa [line] using hn⟩
      · left
        exact ⟨_,sample_mem hd.le q, by simpa [line] using hp⟩
    · exact Or.inl ⟨hω,bad⟩
  have ha : μ.real A = 2*normalTail K := zero_maximum h hd hK
  have hd' : μ.real D = 2*normalTail K := zero_maximum (neg_law h) hd hK
  have hh := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  linarith [measureReal_union_le (μ := μ) A D]

def follow (f : ℝ → ℝ) (v b r : ℝ) :=
  {x : ℝ → ℝ | |x v - f v| ≤ b} \ gridAbove (fun x w => |x w - f w|) r v

theorem follow_meas (f : ℝ → ℝ) (v b r : ℝ) : MeasurableSet (follow f v b r) :=
  MeasurableSet.diff (measurableSet_le (by fun_prop) measurable_const)
    (measurable_grid (fun x w => |x w - f w|) (fun _ => by fun_prop) _ _)

theorem follow_iff (h : DriverLaw μ B T c) {ω : Ω} {f : ℝ → ℝ} (hf : Continuous f)
    (hv : 0 ≤ v) (b r : ℝ) :
    past B v ω ∈ follow f v b r ↔
      |B ω v - f v| ≤ b ∧ ∀ w ∈ Set.Icc (0:ℝ) v, |B ω w - f w| ≤ r := by
  have hp (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) v) : past B v ω w = B ω w := by
    simp only [past, min_eq_right hw.2, max_eq_right hw.1]
  have he : past B v ω ∈ gridAbove (fun x w => |x w - f w|) r v ↔
      ∃ w ∈ Set.Icc (0:ℝ) v, r < |B ω w - f w| := by
    have ec : Continuous (fun w => |past B v ω w - f w|) := by
      have := h.continuousB ω
      unfold past
      fun_prop
    change (∃ q, r < |past B v ω (sample v q) - f (sample v q)|) ↔ _
    rw [← crosses_iff (X := fun _ : Unit => fun w => |past B v ω w - f w|) (ω := ())
      hv (fun _ _ => ec.continuousWithinAt)]
    apply exists_congr
    intro w
    apply and_congr_right
    intro hw
    exact iff_of_eq (by dsimp only; rw [hp w hw])
  simp only [follow, Set.mem_sdiff, Set.mem_ofPred_eq, he, hp v ⟨hv,le_rfl⟩,
    not_exists, not_and, not_lt]

theorem direction {f : ℝ → ℝ} {b r : ℝ}
    [IsProbabilityMeasure μ] (hp : 0 < μ.real (past B v ⁻¹' follow f v b r)) :
    ∃ (e : ℝ) (S : Set (ℝ → ℝ)), (e = 1 ∨ e = -1) ∧ MeasurableSet S ∧
      0 < μ.real (past B v ⁻¹' S) ∧ S ⊆ follow f v b r ∧
      ∀ x ∈ S, e * (x v - f v) ≤ 0 := by
  let G := follow f v b r
  let L := G ∩ {x | x v ≤ f v}
  let R := G ∩ {x | f v ≤ x v}
  have hu : G = L ∪ R := by
    ext x
    simp only [L, R, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, ← and_or_left]
    simp [le_total]
  have hn : 0 < μ.real (past B v ⁻¹' L) + μ.real (past B v ⁻¹' R) := by
    rw [← show G = follow f v b r from rfl, hu, Set.preimage_union] at hp
    exact hp.trans_le (measureReal_union_le _ _)
  by_cases hs : 0 < μ.real (past B v ⁻¹' L)
  · exact ⟨1,L,Or.inl rfl,(follow_meas ..).inter (measurableSet_le
      (measurable_pi_apply _) measurable_const),hs,Set.inter_subset_left,
      fun x hx => by rw [one_mul]; exact sub_nonpos.mpr hx.2⟩
  · exact ⟨-1,R,Or.inr rfl,(follow_meas ..).inter (measurableSet_le
      measurable_const (measurable_pi_apply _)),by linarith,Set.inter_subset_left,
      fun x hx => by rw [neg_one_mul]; exact neg_nonpos.mpr (sub_nonneg.mpr hx.2)⟩

end Wiener
end Entrance
