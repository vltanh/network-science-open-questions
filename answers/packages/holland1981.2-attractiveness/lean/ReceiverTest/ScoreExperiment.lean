module

public import ReceiverTest.ScoreGaussian

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Score

variable {ι : Type} [Fintype ι] {k : ℕ} {p : ι → State → ℝ} {V : ι → State → Vec k}
    {d L : ℝ}

lemma categorical_block (h : Frame p V d L) (i : ι) (m : Measure State)
    [IsProbabilityMeasure m] (hm : ∀ s, m.real {s} = p i s) :
    Block m (V i) (p i) (V i) := by
  have he (f : State → ℝ) : (∫ s, f s ∂m) = ∑ s, p i s * f s := by
    rw [integral_fintype Integrable.of_finite]
    simp only [hm, smul_eq_mul]
  refine ⟨measurable_of_countable _, ?_, Integrable.of_finite, ?_⟩
  · intro w
    refine ⟨measurable_of_countable _, ?_, (he _).trans (h.mean i w), he _, ?_⟩
    · apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable
        (∑ s, ‖⟪V i s,w⟫‖)
      exact Eventually.of_forall fun s => single_le_sum (f := fun u => ‖⟪V i u,w⟫‖)
        (fun _ _ => norm_nonneg _) (mem_univ s)
    · rw [he]
      exact le_mul_of_one_le_left (fourthAt_nonneg h i w) (by norm_num)
  · rw [he]
    exact le_mul_of_one_le_left (fourthEnergy_nonneg h i) (by norm_num)

abbrev DrawPair := State × (State → ℝ)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma replacement_law (h : Frame p V d L) (Y : ι → Ω → State)
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ)
    (hl : ∀ i s, (μ.map (Y i)).real {s} = p i s) :
    ∃ (ν : ι → Measure DrawPair) (X G : ι → DrawPair → Vec k),
      (∀ i, IsProbabilityMeasure (ν i)) ∧
      (∀ i, Block (ν i) (X i) (p i) (V i)) ∧
      (∀ i, Block (ν i) (G i) (p i) (V i)) ∧
      μ.map (fun z => ‖∑ i, V i (Y i z)‖^2) =
        (Measure.pi ν).map (fun z => ‖∑ i, X i (z i)‖^2) ∧
      (Measure.pi ν).map (fun z => ‖∑ i, G i (z i)‖^2) = chiLaw k := by
  let m (i : ι) := μ.map (Y i)
  let ν (i : ι) := (m i).prod (normalProduct State)
  let X := fun (i : ι) (z : DrawPair) => V i z.1
  let G := fun (i : ι) (z : DrawPair) => normalBlock (p i) (V i) z.2
  refine ⟨ν,X,G,fun _ => by unfold ν m; infer_instance, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (categorical_block h i (m i) (hl i)).comp measurePreserving_fst
  · intro i
    exact (normalBlock_law h i).comp measurePreserving_snd
  · let f := fun z : ι → State => ‖∑ i, V i (z i)‖^2
    have hf : Measurable f := measurable_of_countable _
    have he := hi.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)
    have hx := measurePreserving_pi ν m (f := fun _ => Prod.fst) (fun _ => measurePreserving_fst)
    change μ.map (f ∘ fun z i => Y i z) = (Measure.pi ν).map (f ∘ fun z i => (z i).1)
    rw [← Measure.map_map hf (measurable_pi_iff.mpr hm), he,
      ← Measure.map_map hf hx.measurable, hx.map_eq]
  · have hg (i) : Measurable (G i) := (measurable_normalBlock _ _).comp measurable_snd
    refine sum_chi_of_char h G hg fun i w => ?_
    change charFun ((ν i).map (normalBlock (p i) (V i) ∘ Prod.snd)) w = _
    have he : (ν i).map Prod.snd = normalProduct State := measurePreserving_snd.map_eq
    rw [← Measure.map_map (measurable_normalBlock _ _) measurable_snd, he, normalBlock_vec_char h]

lemma graph_experiment {x : Odds} {b : ℕ → ℝ} {P : Rows}
    [∀ n, IsProbabilityMeasure (P n)] (hl : graphNull x b P)
    {n : ℕ} {c C q : ℝ} (hr : regular (x n) (b n) c C q)
    (hn : 4 ≤ n) (hd : 1 ≤ n*q) :
    ∃ (V : Pair n → State → Vec (n-1)) (ν : Pair n → Measure DrawPair)
      (X G : Pair n → DrawPair → Vec (n-1)),
      Frame (weight (x n) (b n)) V (n*q) (16*K c C) ∧
      (∀ i, IsProbabilityMeasure (ν i)) ∧
      (∀ i, Block (ν i) (X i) (weight (x n) (b n) i) (V i)) ∧
      (∀ i, Block (ν i) (G i) (weight (x n) (b n) i) (V i)) ∧
      (P n).map (fun z => quadraticScore (x n) (b n) z.1) =
        (Measure.pi ν).map (fun z => ‖∑ i, X i (z i)‖^2) ∧
      (Measure.pi ν).map (fun z => ‖∑ i, G i (z i)‖^2) = chiLaw (n-1) := by
  obtain ⟨V,hV,hs⟩ := projected_frame hr hn hd
  let Y := fun e (z : Row n) => draw z.1 e
  have hm (e) : Measurable (Y e) := measurable_of_countable _
  have hY (e) (s : State) : ((P n).map (Y e)).real {s} = weight (x n) (b n) e s := by
    rw [map_measureReal_apply (hm e) (measurableSet_singleton _)]
    have he : Y e ⁻¹' {s} =
        {z | z.1 e.val.1 e.val.2 = s.1 ∧ z.1 e.val.2 e.val.1 = s.2} := by
      ext z
      simp [Y, draw, Prod.ext_iff]
    rw [he]
    exact (hl n).2 _ _ e.property.ne _ _
  obtain ⟨ν,X,G,hν,hx,hg,he,hg'⟩ := replacement_law hV Y hm (hl n).1 hY
  refine ⟨V,ν,X,G,hV,hν,hx,hg,?_,hg'⟩
  simp only [hs]
  exact he

end Score
end ReceiverTest
