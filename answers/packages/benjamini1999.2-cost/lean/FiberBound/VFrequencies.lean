module

public import FiberBound.VTags

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Label

open MeasureTheory Virtual.Tree

variable {A H : Type} [Fintype H] [Nonempty H] {B : Window A}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {C : Ω → Site A H → Finset (Site A H)}

lemma measurable_label [Countable (FreeGroup A)] (hr : readable C)
    (x : FreeGroup A) (s : Tag B H) :
    MeasurableSet {ω | label B (C ω) x = s} := by
  let D := {f : Slot B H → Finset (Site A H) // encode f = s}
  have he : {ω | label B (C ω) x = s} =
      {ω | ∃ f : D, ∀ u, view B (C ω) x u = f.val u} := by
    ext ω
    exact ⟨fun h => ⟨⟨_,h⟩,fun _ => rfl⟩,by
      rintro ⟨f,h⟩
      exact (congrArg encode (funext h)).trans f.property⟩
  rw [he,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun f => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun u => ?_
  exact hr (shift x (site u)) {K | translate x⁻¹ K = f.val u}

def bit (p : Prop) : ℝ := if p then 1 else 0

lemma bit_int {p : Ω → Prop} (h : MeasurableSet {ω | p ω}) :
    Integrable (fun ω => bit (p ω)) μ := by
  refine ((integrable_const (μ := μ) (1:ℝ)).indicator h).congr (.of_forall fun ω => ?_)
  by_cases hp : p ω <;> simp [bit,hp]

lemma bit_nn (p : Prop) : 0 ≤ bit p := by
  unfold bit
  split <;> norm_num

@[simp] lemma bit_sum {T : Type} [Fintype T] (x : T) :
    (∑ s, bit (x = s)) = 1 := by simp [bit]

def freq (μ : Measure Ω) (C : Ω → Site A H → Finset (Site A H))
    (x : FreeGroup A) (s : Tag B H) :=
  ∫ ω, bit (label B (C ω) x = s) ∂μ

def joint (μ : Measure Ω) (C : Ω → Site A H → Finset (Site A H))
    (a : A) (s t : Tag B H) :=
  ∫ ω, bit (label B (C ω) 1 = s ∧ label B (C ω) (letter (a,true)) = t) ∂μ

omit [Fintype H] [IsProbabilityMeasure μ] in
lemma freq_shift (ht : stable μ C) (x : FreeGroup A) (s : Tag B H) :
    freq μ C x s = freq μ C 1 s := by
  obtain ⟨τ,hτ,h⟩ := ht x
  rw [freq,← hτ.integral_comp' (fun ω => bit (label B (C ω) x = s)),freq]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only [label]
  rw [label_shift_view _ _ x (h ω)]

lemma law_balanced [Fintype A] (hc : ∀ ω, cells (C ω)) (hr : readable C) (ht : stable μ C) :
    balanced (freq (B := B) μ C 1) (joint μ C) := by
  let _ : Countable (FreeGroup A) := Virtual.Tree.countable
  have hj (a : A) (s t : Tag B H) :
      Integrable (fun ω => bit (label B (C ω) 1 = s ∧ label B (C ω) (letter (a,true)) = t)) μ :=
    bit_int ((measurable_label hr _ s).inter (measurable_label hr _ t))
  refine ⟨fun s => integral_nonneg (fun _ => bit_nn _),?_,
    fun _ _ _ => integral_nonneg (fun _ => bit_nn _),?_,?_,?_⟩
  · unfold freq
    rw [← integral_finsetSum _ (fun s _ => bit_int (measurable_label hr 1 s))]
    simp
  · intro a s t h
    unfold joint
    have hn (ω : Ω) : ¬ (label B (C ω) 1 = s ∧ label B (C ω) (letter (a,true)) = t) := by
      rintro ⟨rfl,rfl⟩
      exact h (by simpa using compatibility (B := B) (hc ω) 1 (a,true))
    simp [bit,hn]
  · intro a s
    unfold joint freq
    rw [← integral_finsetSum _ (fun t _ => hj a s t)]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    by_cases h : label B (C ω) 1 = s <;> simp [bit,h]
  · intro a t
    rw [← freq_shift ht (letter (a,true))]
    unfold joint freq
    rw [← integral_finsetSum _ (fun s _ => hj a s t)]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    by_cases h : label B (C ω) (letter (a,true)) = t <;> simp [bit,h]


lemma mean [Fintype A] (hr : readable C) (g : Tag B H → ℝ) :
    (∑ s, freq μ C 1 s * g s) = ∫ ω, g (label B (C ω) 1) ∂μ := by
  let _ : Countable (FreeGroup A) := Virtual.Tree.countable
  simp only [freq,← integral_mul_const]
  rw [← integral_finsetSum _ (fun s _ => (bit_int (measurable_label hr 1 s)).mul_const (g s))]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp [bit,ite_mul]

variable {G : Type} [Group G] {R : Site A H → Site A H → Prop}
  {e : G ≃ Site A H} {S : Finset G}

lemma reward_root (he : treeChart R e S) (hb : covers R B)
    {c : Site A H → Finset (Site A H)} (hc : cells c) :
    (reward R (label B c 1):ℝ) = ∑ h : H, induced R (c (1,h)) (1,h) := by
  unfold reward
  rw [Nat.cast_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← Patch.neighbor_count he hb _ 1]
  congr 2
  refine filter_congr fun u _ => ?_
  rw [root_id,Patch.selected,shift_id]
  change (R _ _ ∧ c (site u) = c (1,h)) ↔ R _ _ ∧ site u ∈ c (1,h)
  exact and_congr_right fun _ => ⟨fun hh => hh ▸ hc.1 (site u),hc.2 _ _⟩

omit [Fintype H] [Nonempty H] [IsProbabilityMeasure μ] in
lemma expected_degree (he : treeChart R e S)
    (ht : ∀ g, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧ ∀ ω v,
      C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) (v : Site A H) :
    (∫ ω, induced R (C ω v) v ∂μ) =
      ∫ ω, induced R (C ω (e 1)) (e 1) ∂μ := by
  let g := e.symm v
  obtain ⟨τ,hτ,h⟩ := ht g
  have hv : v = move e g (e 1) := by simp [g,move_apply]
  rw [← hτ.integral_comp' (fun ω => induced R (C ω v) v)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [hv,h,induced_map _ (he.1.move_iff _)]

end Label
open Label MeasureTheory

/-- Companion Lemma 9 `lem:tagFrequencies`.
An invariant finite-cell partition supplies balanced one-site and edge frequencies. -/
theorem tagFrequencies {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) :
    lawScores R e ⊆ invariantProgram R B := by
  rintro _ ⟨Ω,m,μ,C,hμ,hc,hr,ht,rfl⟩
  let _ : Nonempty H := ⟨(e 1).2⟩
  have hs : stable μ C := by
    intro x
    obtain ⟨g,hg⟩ := he.2 x
    rw [← hg]
    exact ht g
  let _ : Countable (FreeGroup A) := Virtual.Tree.countable
  have hrr : readable C := hr
  refine ⟨_,_,law_balanced (B := B) hc hr hs,?_⟩
  rw [value,mean hr (fun s : Tag B H => (reward R s:ℝ))]
  have hh : (∫ ω, (reward R (label B (C ω) 1):ℝ) ∂μ) =
      ∫ ω, ∑ h : H, induced R (C ω (1,h)) (1,h) ∂μ :=
    integral_congr_ae (.of_forall fun ω => reward_root he hb (hc ω))
  rw [hh,integral_finsetSum]
  · simp only [expected_degree he ht,sum_const,card_univ,nsmul_eq_mul]
    exact (mul_div_cancel_left₀ _ (by positivity : (Fintype.card H:ℝ) ≠ 0)).symm
  · intro h _
    exact hrr.int (1,h) (fun K => induced R K (1,h)) S.card (fun _ => he.1.bound _ _)

end Virtual

end FiberBound
