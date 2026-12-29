module

public import FiberBound.VFrequencies
public import FiberBound.VMarginalDefs
public import FiberBound.VAverage

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Marginal

open Label MeasureTheory
open scoped ENNReal

/-- Companion Lemma 6 `lem:queryWindow`.
A common window covers all translates of the query by the coset representatives. -/
theorem queryWindow {A H I G : Type} [Fintype A] [Fintype H] [Fintype I] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (q : I → G) :
    ∃ (B : Window A) (T : H → I → Slot B H), covers R B ∧ table e q T := by
  obtain ⟨W,hW⟩ := windowExists R e S he
  let t := fun y : H × I => e (e.symm (1,y.1) * q y.2)
  obtain ⟨B,hT,hB⟩ := span_cover (W.val ∪ univ.image (fun y => (t y).1))
  have h (h : H) (i : I) : (t (h,i)).1 ∈ B.val :=
    hT (mem_union_right _ (mem_image_of_mem (fun y => (t y).1) (mem_univ (h,i))))
  exact ⟨B,fun j i => (⟨_,h j i⟩,(t (j,i)).2),
    ⟨fun j v hv => hT (mem_union_left _ (hW.1 j v hv)),hB⟩,fun _ _ => rfl⟩

variable {A H G V I : Type} [Group G] {B : Window A}

lemma uniform_sub (e : G ≃ V) (q : I → G) : finiteLaws e q ⊆ laws e q := by
  intro d hd
  obtain ⟨Ω, f, C, hΩ, hc, ht, hq⟩ := hd
  let m : MeasurableSpace Ω := ⊤
  let i : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let z : ℝ≥0∞ := (Fintype.card Ω : ℝ≥0∞)⁻¹
  refine ⟨Ω, m, z • Measure.count, C, ⟨?_⟩, hc,
    (fun _ _ => MeasurableSpace.measurableSet_top), ?_, ?_⟩
  · have he : (Measure.count : Measure Ω) Set.univ = Fintype.card Ω := by
      simp
    rw [smul_apply, he, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (Fintype.card_pos (α:=Ω)).ne')
      (ENNReal.natCast_ne_top _)
  · intro g
    obtain ⟨τ,hτ⟩ := ht g
    let t : Ω ≃ᵐ Ω := ⟨τ,measurable_of_countable _,measurable_of_countable _⟩
    refine ⟨t, MeasurePreserving.smul_measure ?_ z, hτ⟩
    refine ⟨t.measurable, Measure.ext ?_⟩
    intro s hs
    rw [Measure.map_apply t.measurable hs, Measure.count_apply (t.measurable hs),
      Measure.count_apply hs, Set.encard_preimage_of_bijective t.bijective]
  · intro o
    rw [hq,integral_smul_measure,integral_count,smul_eq_mul,div_eq_inv_mul]
    simp [z]


variable {R : Site A H → Site A H → Prop} {e : G ≃ Site A H} {S : Finset G}
  {q : I → G} {T : H → I → Slot B H}

lemma sample (hT : table e q T) (h : H) (i : I) :
    site (T h i) = move e (e.symm (1,h)) ((e ∘ q) i) := by
  simp [hT h i,move_apply]

lemma encode_pattern [Nonempty H] (hT : table e q T) (h : H)
    {C D : Site A H → Finset (Site A H)} (hc : cells C)
    (ht : ∀ v, D (move e (e.symm (1,h)) v) =
      (C v).map (move e (e.symm (1,h))).toEmbedding) :
    coded T (label B D 1) h = pattern (e ∘ q) C := by
  funext i j
  rw [coded,pattern,decide_eq_decide,root_id,sample hT,sample hT,ht,ht]
  rw [map_inj]
  exact ⟨fun he => by rw [← he]; exact hc.1 _,fun hm => hc.2 _ _ hm⟩

variable [Fintype H]

lemma weight_real (T : H → I → Slot B H) (s : Tag B H) (o : Shape I) :
    (weight T s o : ℝ) = (∑ h, bit (coded T s h = o)) / Fintype.card H := by
  simp [weight,bit]

variable [Fintype A]

lemma expand (T : H → I → Slot B H) (w : Tag B H → ℝ) (o : Shape I) :
    readout T w o =
      (∑ h, ∑ s, w s * bit (coded T s h = o)) / Fintype.card H := by
  simp only [readout,weight_real,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]


lemma laws_sub (he : treeChart R e S) (hT : table e q T) : laws e q ⊆ program T := by
  rintro d ⟨Ω,m,μ,C,hμ,hc,hr,ht,hd⟩
  let _ : Nonempty H := ⟨(e 1).2⟩
  have hs : stable μ C := by
    intro x
    obtain ⟨g,hg⟩ := he.2 x
    rw [← hg]
    exact ht g
  refine ⟨_,_,law_balanced (B := B) hc hr hs,?_⟩
  funext o
  have hx (h : H) : ∑ s, freq μ C 1 s * bit (coded T s h = o) = d o := by
    obtain ⟨τ,hτ,hs⟩ := ht (e.symm (1,h))
    let g := fun s => bit (coded T s h = o)
    rw [mean hr g,← hτ.integral_comp' (fun ω => g (label B (C ω) 1)),hd]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    dsimp only [g]
    rw [encode_pattern hT h (hc ω) (hs ω)]
    rfl
  rw [expand]
  simp_rw [hx]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

end Marginal

end Virtual

end FiberBound
