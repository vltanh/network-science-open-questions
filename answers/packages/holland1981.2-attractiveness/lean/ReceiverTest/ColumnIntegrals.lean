module

public import ReceiverTest.ColumnMGF
public import Mathlib.Probability.Independence.Integration

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

variable {Ω : Type} [MeasurableSpace Ω]

structure MeanBound (P : Measure Ω) (f : Ω → ℝ) (B : ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ f ω
  integrable : Integrable f P
  estimate : (∫ ω, f ω ∂P) ≤ B

namespace MeanBound

variable {P : Measure Ω} {f g : Ω → ℝ} {B C : ℝ}

lemma relax (h : MeanBound P f B) (hb : B ≤ C) : MeanBound P f C :=
  ⟨h.nonneg,h.integrable,h.estimate.trans hb⟩

lemma add (hf : MeanBound P f B) (hg : MeanBound P g C) :
    MeanBound P (fun ω => f ω+g ω) (B+C) := by
  refine ⟨fun ω => add_nonneg (hf.nonneg _) (hg.nonneg _),hf.integrable.add hg.integrable,?_⟩
  rw [integral_add hf.integrable hg.integrable]
  exact add_le_add hf.estimate hg.estimate

lemma constant [IsProbabilityMeasure P] (c : ℝ) (hc : 0 ≤ c) :
    MeanBound P (fun _ => c) c :=
  ⟨fun _ => hc,integrable_const _,by simp⟩

lemma scale (h : MeanBound P f B) (c : ℝ) (hc : 0 ≤ c) :
    MeanBound P (fun ω => c*f ω) (c*B) := by
  refine ⟨fun _ => mul_nonneg hc (h.nonneg _),h.integrable.const_mul c,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.estimate hc

lemma multiply (hf : MeanBound P f B) (hg : MeanBound P g C) (hi : IndepFun f g P) :
    MeanBound P (fun ω => f ω*g ω) (B*C) := by
  refine ⟨fun _ => mul_nonneg (hf.nonneg _) (hg.nonneg _),
    hi.integrable_mul hf.integrable hg.integrable,?_⟩
  rw [hi.integral_fun_mul_eq_mul_integral hf.integrable.aestronglyMeasurable
    hg.integrable.aestronglyMeasurable]
  exact mul_le_mul hf.estimate hg.estimate (integral_nonneg hg.nonneg)
    ((integral_nonneg hf.nonneg).trans hf.estimate)

variable [Countable Ω] [MeasurableSingletonClass Ω]

lemma dominate (h : MeanBound P f B) (hg : ∀ ω, 0 ≤ g ω) (he : ∀ ω, g ω ≤ f ω) :
    MeanBound P g B := by
  have hi : Integrable g P := h.integrable.mono_nonneg (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall hg) (Eventually.of_forall he)
  exact ⟨hg,hi,(integral_mono hi h.integrable he).trans h.estimate⟩

lemma absolute (h : MeanBound P f B) (he : ∀ ω, |g ω| ≤ f ω) :
    Integrable g P ∧ |∫ ω, g ω ∂P| ≤ B := by
  have hg := h.dominate (g := fun ω => |g ω|) (fun _ => abs_nonneg _) he
  have hi : Integrable g P := h.integrable.mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact he ω)
  have hn := norm_integral_le_integral_norm (μ := P) g
  simp only [Real.norm_eq_abs] at hn
  exact ⟨hi,hn.trans hg.estimate⟩

end MeanBound

variable [Countable Ω] [MeasurableSingletonClass Ω] {P : Measure Ω} {S : Ω → ℝ}

def expControl (P : Measure Ω) (S : Ω → ℝ) (r B : ℝ) : Prop :=
  MeanBound P (fun ω => Real.exp (|S ω|/r)) B

lemma exp_control {r K : ℝ} (hr : 1 ≤ r) (h : mgfEstimate P S (K*r^2)) :
    expControl P S r (2*Real.exp K) := by
  have hp : 0 < r := by linarith
  have he (t : ℝ) (ht : |t| = 1/r) :
      MeanBound P (fun ω => Real.exp (t*S ω)) (Real.exp K) := by
    obtain ⟨hi,hh⟩ := h t (ht.le.trans ((div_le_one hp).mpr hr))
    have hs : K*r^2*t^2 = K := by
      rw [← sq_abs t,ht]
      field_simp
    rw [hs] at hh
    exact ⟨fun _ => (Real.exp_pos _).le,hi,hh⟩
  have h₁ := he (1/r) (abs_of_pos (by positivity))
  have h₂ := he (-(1/r)) (by rw [abs_neg,abs_of_pos (by positivity)])
  rw [two_mul]
  refine (h₁.add h₂).dominate (g := fun ω => Real.exp (|S ω|/r)) (fun _ => (Real.exp_pos _).le) ?_
  intro ω
  rcases le_total 0 (S ω) with h|h
  · rw [abs_of_nonneg h,show S ω/r = 1/r*S ω by ring]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h,show -S ω/r = -(1/r)*S ω by ring]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma expControl.moment {r B : ℝ} (h : expControl P S r B) (hr : 0 < r) (k : ℕ) :
    MeanBound P (fun ω => |S ω|^k) ((k.factorial:ℝ)*r^k*B) := by
  refine (MeanBound.scale h ((k.factorial:ℝ)*r^k) (by positivity)).dominate (fun _ => by positivity) ?_
  intro ω
  have hp := Real.pow_div_factorial_le_exp (|S ω|/r) (by positivity) k
  rw [div_pow] at hp
  have hk : 0 < (k.factorial:ℝ) := by positivity
  rw [div_le_iff₀ hk,div_le_iff₀ (by positivity : 0 < r^k)] at hp
  exact hp.trans_eq (by ring)

end ColumnCenter

end ReceiverTest
