module

public import Entrance.ForwardBound
public import Entrance.Criteria

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

open Estimates

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Ω → ℝ → ℝ} {t : ℝ}

structure SamplingLaw (μ : Measure Ω) (M : Ω → ℝ → ℝ) (t : ℝ) : Prop where
  eval : ∀ s, 0 < s → Measurable (fun ω => M ω s)
  small : ∀ᵐ ω ∂μ, Tendsto (fun s => M ω s/s) atTop (𝓝 0)
  law : ∀ A : GraphArray, Scaling A t → ∀ (m : ℕ) (s : Fin m → ℝ), (∀ i, 0 < s i) →
    ∀ F : (Fin m → ℝ) → ℝ, Continuous F → (∃ C : ℝ, ∀ z, |F z| ≤ C) →
      Tendsto (fun n => experiment A n (fun _ Y => F (fun i => Y (s i)))) atTop
        (𝓝 (∫ ω, F (fun i => M ω (s i)) ∂μ))

lemma terminal_small (H : SamplingLaw μ M t) (η : ℝ) :
    Tendsto (fun j : ℕ => ∫ ω, clip η (M ω (j+1) / (j+1)) ∂μ) atTop (𝓝 0) := by
  have hc : Continuous (clip η) := by unfold clip; fun_prop
  have ht : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun j : ℕ => ∫ ω, clip η (M ω (j+1) / (j+1)) ∂μ)
      atTop (𝓝 (∫ _ω : Ω, clip η 0 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (hc.measurable.comp
        ((H.eval (j+1) (by positivity)).div_const _)).aestronglyMeasurable)
      (integrable_const _) (fun _ => Eventually.of_forall fun _ => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact clip_bound _ _
    exact H.small.mono fun ω hω => (hc.tendsto _).comp (hω.comp ht)
  simpa [clip] using hl

def tol (j : ℕ) : ℝ := (1/2 : ℝ)^j

lemma tol_pos (j : ℕ) : 0 < tol j := by unfold tol; positivity

lemma tol_sum : Summable tol :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma choose_horizon (H : SamplingLaw μ M t) (j : ℕ) :
    ∃ T : ℝ, (j:ℝ)+1 ≤ T ∧ 8 ≤ T^2*(tol j)^2 ∧
      (∫ ω, clip ((tol j)^2) (M ω T / T) ∂μ) < tol j := by
  have hp := tol_pos j
  have ht : Tendsto (fun l : ℕ => (l:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun l : ℕ => ((l:ℝ)+1)^2*(tol j)^2) atTop atTop :=
    (ht.atTop_pow₀ (by decide)).atTop_mul_const (by positivity)
  obtain ⟨l,h₁,h₂,h₃⟩ := ((ht.eventually (eventually_ge_atTop ((j:ℝ)+1))).and
    ((hm.eventually (eventually_ge_atTop 8)).and
      ((terminal_small H ((tol j)^2)).eventually_lt_const hp))).exists
  exact ⟨l+1,h₁,h₂,h₃⟩

lemma choose_mesh {T : ℝ} (hT : 0 < T) (j : ℕ) :
    ∃ k : ℕ, 0 < k ∧ T/k ≤ tol j ∧ Fine T (tol j) k := by
  let h := tol j
  have hp : 0 < h := tol_pos j
  obtain ⟨k,hk⟩ := exists_nat_gt (max (T/h) (T^2*(2*h^2+(T*h^2/2)^2)^2/h^2))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hk
  have hk' : 0 < (k:ℝ) := lt_trans (by positivity) h₁
  refine ⟨k,by exact_mod_cast hk', ?_, ?_⟩
  · rw [div_le_iff₀ hk',mul_comm]
    exact (div_lt_iff₀ hp).mp h₁ |>.le
  · unfold Fine
    rw [div_mul_eq_mul_div,div_le_iff₀ hk',mul_comm ((tol j)^2)]
    exact (div_lt_iff₀ (sq_pos_of_pos hp)).mp h₂ |>.le

omit [IsProbabilityMeasure μ] in
lemma one_level (H : SamplingLaw μ M t) {A : GraphArray} (ha : Scaling A t)
    {T : ℝ} (hT : 0 < T) (η : ℝ) :
    Tendsto (fun r => experiment A r (fun _ Y => clip η (Y T/T))) atTop
      (𝓝 (∫ ω, clip η (M ω T/T) ∂μ)) :=
  H.law A ha 1 (fun _ => T) (fun _ => hT)
    (fun y => clip η (y 0/T)) (by unfold clip; fun_prop) ⟨1,fun _ => clip_bound _ _⟩

structure Scheme (t : ℝ) where
  T : ℕ → ℝ
  k : ℕ → ℕ
  pos : ∀ j, 0 < T j
  count : ∀ j, 0 < k j
  large : Tendsto T atTop atTop
  mesh : Tendsto (fun j => T j / k j) atTop (𝓝 0)
  estimate : ∀ A : GraphArray, Scaling A t → ∀ j,
    ∀ᶠ r in atTop, risk A r (T j) (k j) ≤ 5 * tol j

/-- Sublinear terminal readings give a sequence of horizons and meshes with summable errors. See `lem:samplelimit`. -/
lemma scheme_exists (H : SamplingLaw μ M t) : Nonempty (Scheme t) := by
  choose T hT ht he using choose_horizon H
  have hp (j) : 0 < T j := lt_of_lt_of_le (by positivity) (hT j)
  choose k hk hm hf using fun j => choose_mesh (hp j) j
  refine ⟨⟨T,k,hp,hk,?_,?_,?_⟩⟩
  · exact tendsto_atTop_mono hT (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop)
  · exact squeeze_zero (fun j => div_nonneg (hp j).le (by positivity)) hm
      tol_sum.tendsto_atTop_zero
  intro A ha j
  filter_upwards [(one_level H ha (hp j) ((tol j)^2)).eventually_lt_const (he j)] with r hr
  linarith only [hr,sampleRisk A r (tol_pos j) (hp j) (hk j) (ht j) (hf j)]

def Scheme.approx (S : Scheme t) (j : ℕ) (Y : ℝ → ℝ) := sample (S.T j) (S.k j) Y

def pairing {k l : ℕ} (y : Fin (k+l) → ℝ) :=
  delta (sorted (step fun i : Fin k => y (Fin.castAdd l i)))
    (sorted (step fun i : Fin l => y (Fin.natAdd k i)))

lemma pairing_cont (k l : ℕ) : Continuous (pairing (k := k) (l := l)) := by
  have h₁ : Continuous (fun y : Fin (k+l) → ℝ => fun i : Fin k => y (Fin.castAdd l i)) :=
    continuous_pi fun _ => continuous_apply _
  have h₂ : Continuous (fun y : Fin (k+l) → ℝ => fun i : Fin l => y (Fin.natAdd k i)) :=
    continuous_pi fun _ => continuous_apply _
  have ha := (sample_cont k).comp h₁
  have hb := (sample_cont l).comp h₂
  exact continuous_const.min (ha.dist hb)

lemma pair_append {k l : ℕ} (T U : ℝ) (Y : ℝ → ℝ) :
    pairing (k := k) (l := l) (fun i => Y (Fin.append (levels T k) (levels U l) i)) =
      delta (sample T k Y) (sample U l Y) := by
  simp [pairing,sample]

omit [IsProbabilityMeasure μ] in
lemma pair_meas (H : SamplingLaw μ M t) (S : Scheme t) (j l : ℕ) :
    Measurable (fun ω => delta (S.approx j (M ω)) (S.approx l (M ω))) := by
  simp only [Scheme.approx,← pair_append]
  apply (pairing_cont _ _).measurable.comp
  refine Measurable.of_eval fun i => H.eval _ ?_
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simpa using levels_pos (S.pos j) a
  simpa using levels_pos (S.pos l) b

omit [IsProbabilityMeasure μ] in
lemma pair_limit (H : SamplingLaw μ M t) (S : Scheme t) (j l : ℕ) {A : GraphArray}
    (ha : Scaling A t) :
    Tendsto (fun n => experiment A n
      (fun _ Y => delta (S.approx j Y) (S.approx l Y))) atTop
      (𝓝 (∫ ω, delta (S.approx j (M ω)) (S.approx l (M ω)) ∂μ)) := by
  let s := Fin.append (levels (S.T j) (S.k j)) (levels (S.T l) (S.k l))
  have hs : ∀ i, 0 < s i := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa [s] using levels_pos (S.pos j) a
    simpa [s] using levels_pos (S.pos l) b
  simpa only [s,pair_append,Scheme.approx] using H.law A ha _ s hs _
    (pairing_cont _ _) ⟨1,fun _ => delta_abs _ _⟩

end Forward
end Entrance
