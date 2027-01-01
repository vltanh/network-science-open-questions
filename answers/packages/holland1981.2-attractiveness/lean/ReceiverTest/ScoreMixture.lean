module

public import ReceiverTest.ScoreDiagonal

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Score

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    {k : ℕ} {p : ι → State → ℝ} {V : ι → State → Vec k} {d L : ℝ}
    {X Y : ι → Ω → Vec k} {ν : ι → Measure Ω} [∀ i, IsProbabilityMeasure (ν i)]

def background (Y : ι → Ω → Vec k) (S : Finset ι) (z : ι → Ω) : Vec k × ℝ :=
  ∑ i ∈ S, (Y i (z i), ‖Y i (z i)‖^2)

omit [Fintype ι] in
lemma measurable_background (hm : ∀ i, Measurable (Y i)) (S : Finset ι) :
    Measurable (background Y S) := by
  unfold background
  fun_prop

omit [MeasurableSpace Ω] in
lemma background_eq (i : ι) (z : ι → Ω) (Y : ι → Ω → Vec k) :
    offDiagonal Y z =
      let r := background Y (univ.erase i) z
      ‖r.1‖^2 - r.2 + 2 * ⟪Y i (z i),r.1⟫ := by
  simp only [background, Prod.fst_sum, Prod.snd_sum]
  rw [offDiagonal, total, diagonal, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => ‖Y j (z j)‖^2) (mem_univ i), norm_add_sq_real]
  ring

lemma background_indep (hm : ∀ i, Measurable (Y i)) (i : ι) :
    IndepFun (background Y (univ.erase i)) (fun z => Y i (z i)) (Measure.pi ν) := by
  let F := fun j w => (Y j w, ‖Y j w‖^2)
  have hf (j) : Measurable (F j) := (hm j).prodMk ((hm j).norm.pow_const _)
  have hi := iIndepFun_pi (μ := ν) (X := F) (fun j => (hf j).aemeasurable)
  have hi' := hi.indepFun_finsetSum_of_notMem
    (fun j => (hf j).comp (measurable_pi_apply j)) (notMem_erase i univ)
  rw [Finset.sum_fn] at hi'
  exact hi'.comp measurable_id measurable_fst

def backgroundConstant (L : ℝ) := 3 + 3*L

lemma background_moments (h : Frame p V d L) (hy : ∀ i, Block (ν i) (Y i) (p i) (V i))
    (S : Finset ι) (w : Vec k) :
    ∃ v ≤ ‖w‖^2, Moments (Measure.pi ν) (fun z => ⟪w,(background Y S z).1⟫)
      v (backgroundConstant L * ‖w‖^4) := by
  let f (i) (z : Ω) := ⟪Y i z,w⟫
  let v (i) := varAt (p i) (V i) w
  have hv : ∑ j ∈ S, v j ≤ ‖w‖^2 := by
    rw [← h.cov]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ => varAt_nonneg h j w)
  have hv₀ : 0 ≤ ∑ j ∈ S, v j := sum_nonneg fun j _ => varAt_nonneg h j w
  have hi := iIndepFun_pi (μ := ν) (X := f)
    (fun j => ((hy j).directional w).measurable.aemeasurable)
  have hs := moments_sum S hi
    (fun j => ((hy j).directional w).comp (measurePreserving_eval ν j))
  refine ⟨_,hv,?_⟩
  have he : (fun z => ⟪w,(background Y S z).1⟫) = fun z => ∑ j ∈ S, f j (z j) := by
    ext z
    rw [real_inner_comm, background, Prod.fst_sum, sum_inner]
  rw [he]
  apply hs.mono
  have hl := h.constant
  calc
    _ ≤ 3*(‖w‖^2)^2 + ∑ j ∈ S, 3*(L*‖w‖^2*v j) :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₀ hv 2) (by norm_num))
        (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (fourthAt_le h j w) (by norm_num))
    _ = 3*(‖w‖^2)^2 + 3*(L*‖w‖^2*(∑ j ∈ S, v j)) := by rw [← mul_sum, ← mul_sum]
    _ ≤ 3*(‖w‖^2)^2 + 3*(L*‖w‖^2*(‖w‖^2)) := by gcongr
    _ = _ := by unfold backgroundConstant; ring

def errorDensity (p : State → ℝ) (V : State → Vec k) (w : Vec k) :=
  varAt p V w + 3*fourthAt p V w

def errorConstant (L : ℝ) := 1 + 3*backgroundConstant L*L

lemma background_error (h : Frame p V d L) (hy : ∀ i, Block (ν i) (Y i) (p i) (V i))
    (S : Finset ι) (i : ι) :
    Integrable (fun z => errorDensity (p i) (V i) (background Y S z).1) (Measure.pi ν) ∧
      (∫ z, errorDensity (p i) (V i) (background Y S z).1 ∂Measure.pi ν) ≤
        errorConstant L * energyAt (p i) (V i) := by
  let B := fun z => (background Y S z).1
  let F := fun s z => ⟪V i s,B z⟫
  choose v hv hm using (fun s => background_moments h hy S (V i s))
  have h₂ (s) : Integrable (fun z => (F s z)^2) (Measure.pi ν) :=
    (hm s).int_pow (by decide) (by decide)
  have h₄ (s) : Integrable (fun z => (F s z)^4) (Measure.pi ν) :=
    (hm s).int_pow (by decide) (by decide)
  have hi₂ := integrable_finsetSum univ (fun s _ => (h₂ s).const_mul (p i s))
  have hi₄ := integrable_finsetSum univ (fun s _ => (h₄ s).const_mul (p i s))
  refine ⟨hi₂.fun_add (hi₄.const_mul _), ?_⟩
  change (∫ z, (∑ s, p i s * (F s z)^2) + 3*(∑ s, p i s * (F s z)^4) ∂Measure.pi ν) ≤ _
  rw [integral_add hi₂ (hi₄.const_mul _), integral_const_mul,
    integral_finsetSum _ (fun s _ => (h₂ s).const_mul _),
    integral_finsetSum _ (fun s _ => (h₄ s).const_mul _)]
  have ht : ∑ s, (∫ z, p i s*(F s z)^2 ∂Measure.pi ν) ≤ energyAt (p i) (V i) := by
    apply sum_le_sum
    intro s _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((hm s).second.trans_le (hv s)) (h.nonneg i s)
  have hf : ∑ s, (∫ z, p i s*(F s z)^4 ∂Measure.pi ν) ≤
      backgroundConstant L * fourthEnergy (p i) (V i) := by
    rw [fourthEnergy, mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [integral_const_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hm s).fourth (h.nonneg i s)
  have hF := (le_mul_of_one_le_left (fourthEnergy_nonneg h i) h.degree).trans
    (fourthEnergy_le h i)
  have hB : 0 ≤ backgroundConstant L := by
    have hl := h.constant
    unfold backgroundConstant
    positivity
  unfold errorConstant
  linarith only [ht,hf,mul_le_mul_of_nonneg_left hF hB]

end Score
end ReceiverTest
