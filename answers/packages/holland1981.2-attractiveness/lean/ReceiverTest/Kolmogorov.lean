module

public import ReceiverTest.Defs

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

def unitValued (F : ℝ → ℝ) : Prop := ∀ t, 0 ≤ F t ∧ F t ≤ 1

lemma unit_probability {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℝ → Set Ω) : unitValued (fun t => μ.real (E t)) :=
  fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩

lemma kol_nonneg (F G : ℝ → ℝ) : 0 ≤ kolmogorov F G :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma kol_bound {F G : ℝ → ℝ} (hF : unitValued F) (hG : unitValued G) (x : ℝ) :
    |F x - G x| ≤ kolmogorov F G := by
  refine le_ciSup (f := fun t => |F t - G t|) ⟨1,?_⟩ x
  rintro _ ⟨y,rfl⟩
  obtain ⟨h₁,h₂⟩ := hF y
  obtain ⟨h₃,h₄⟩ := hG y
  rw [abs_le]
  constructor <;> linarith

lemma kol_le {F G : ℝ → ℝ} {ε : ℝ} (h : ∀ t, |F t - G t| ≤ ε) :
    kolmogorov F G ≤ ε := ciSup_le h

lemma kol_translate (F G : ℝ → ℝ) (a b : ℝ) (hb : b ≠ 0) :
    kolmogorov (fun t => F (a+b*t)) (fun t => G (a+b*t)) = kolmogorov F G := by
  have h : Function.Surjective (fun t : ℝ => a + b*t) := by
    intro y
    exact ⟨(y-a)/b, by dsimp; rw [mul_div_cancel₀ _ hb]; ring⟩
  exact h.iSup_comp (fun t => |F t - G t|)

lemma tendsto_kol_iff {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hF : ∀ n, unitValued (F n))
    (hG : unitValued G) :
    Tendsto (fun n => kolmogorov (F n) G) atTop (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, |F n t - G t| < ε := by
  constructor
  · intro h ε hε
    filter_upwards [h.eventually_lt_const hε] with n hn t
    exact (kol_bound (hF n) hG t).trans_lt hn
  · intro h
    refine tendsto_order.mpr ⟨fun _ hm => Eventually.of_forall fun n =>
      hm.trans_le (kol_nonneg _ _),?_⟩
    intro ε hε
    filter_upwards [h (ε/2) (by positivity)] with n hn
    exact (kol_le fun t => (hn t).le).trans_lt (by linarith)

lemma local_sandwich {G : ℝ → ℝ} (hg : Continuous G) (t ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ |G (t-δ) - G t| < ε ∧ |G (t+δ) - G t| < ε := by
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := t)) ε hε
  refine ⟨r/2,by positivity,?_,?_⟩
  · rw [← Real.dist_eq]
    apply h
    rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by positivity : 0 < r/2)]
    linarith
  · rw [← Real.dist_eq]
    apply h
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity : 0 < r/2)]
    linarith

lemma kol_of_pointwise {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hF : ∀ n, unitValued (F n))
    (hG : unitValued G) (hf : ∀ n, Monotone (F n)) (hg : Monotone G)
    (hc : Continuous G) (hl : Tendsto G atBot (𝓝 0)) (hu : Tendsto G atTop (𝓝 1))
    (hp : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    Tendsto (fun n => kolmogorov (F n) G) atTop (𝓝 0) := by
  rw [tendsto_kol_iff hF hG]
  intro ε hε
  let r := ε/4
  have hr : 0 < r := by unfold r; positivity
  have h₀ : 4*r = ε := by unfold r; ring
  obtain ⟨l,hleft⟩ := (hl.eventually_lt_const hr).exists
  obtain ⟨u,hright⟩ := (hu.eventually_const_lt (show 1-r < 1 by linarith)).exists
  choose δ hδ hlo hhi using fun x => local_sandwich hc x r hr
  let U (x : ℝ) := Set.Ioo (x-δ x) (x+δ x)
  obtain ⟨s,hs⟩ := (isCompact_Icc (a := l) (b := u)).elim_finite_subcover
    U (fun _ => isOpen_Ioo) (fun x _ => Set.mem_iUnion.mpr ⟨x,by
      exact ⟨sub_lt_self _ (hδ _),lt_add_of_pos_right _ (hδ _)⟩⟩)
  have close (x) : ∀ᶠ n in atTop, |F n x - G x| < r := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hp x) r hr)
  have hfin : ∀ᶠ n in atTop, ∀ x ∈ s,
      |F n (x-δ x)-G (x-δ x)| < r ∧ |F n (x+δ x)-G (x+δ x)| < r :=
    (eventually_all_finset s).mpr fun x _ => (close _).and (close _)
  filter_upwards [close l,close u,hfin] with n h₁ h₂ h₃ t
  rw [abs_lt]
  by_cases tl : t < l
  · have a := (abs_lt.mp h₁).2
    constructor <;> linarith only [a,hleft,h₀,hr,(hF n t).1,(hG t).1,hf n tl.le,hg tl.le]
  by_cases tu : u < t
  · have a := (abs_lt.mp h₂).1
    constructor <;> linarith only [a,hright,h₀,hr,(hF n t).2,(hG t).2,hf n tu.le,hg tu.le]
  obtain ⟨x,hx,hxt⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_Icc.mpr ⟨le_of_not_gt tl,le_of_not_gt tu⟩))
  have ha := (abs_lt.mp (h₃ x hx).1).1
  have hb := (abs_lt.mp (h₃ x hx).2).2
  have h₄ := (abs_lt.mp (hlo x)).1
  have h₅ := (abs_lt.mp (hhi x)).2
  constructor <;> linarith only [ha,hb,h₄,h₅,h₀,hr,hf n hxt.1.le,hf n hxt.2.le,
    hg hxt.1.le,hg hxt.2.le]

end ReceiverTest
