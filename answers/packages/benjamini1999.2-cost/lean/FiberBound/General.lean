module

public import FiberBound.Transport

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory

variable {G V : Type} [Group G] {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

lemma cayley.move_iff (he : cayley R e S) (g : G) (v w : V) :
    R (move e g v) (move e g w) ↔ R v w := by
  obtain ⟨a,rfl⟩ := e.surjective v
  obtain ⟨b,rfl⟩ := e.surjective w
  simp [move_apply, he.2.2.2, mul_assoc]

lemma induced_map (p : Equiv.Perm V) (hp : ∀ v w, R (p v) (p w) ↔ R v w)
    (K : Finset V) (v : V) :
    induced R (K.map p.toEmbedding) (p v) = induced R K v := by
  unfold induced
  rw [filter_map]
  simp [hp]

lemma cayley.degree (he : cayley R e S) (K : Finset V) (g : G) :
    induced R K (e g) = ∑ s ∈ S, if e (g*s) ∈ K then (1:ℝ) else 0 := by
  rw [induced,sum_boole]
  congr 1
  symm
  refine card_bij (fun s _ => e (g*s)) ?_ ?_ ?_
  · intro s hs
    exact mem_filter.mpr ⟨(mem_filter.mp hs).2, (he.2.2.2 _ _).mpr
      (by simpa using (mem_filter.mp hs).1)⟩
  · intro s _ t _ h
    exact mul_left_cancel (e.injective h)
  · intro v hv
    obtain ⟨u,rfl⟩ := e.surjective v
    refine ⟨g⁻¹*u,mem_filter.mpr ⟨(he.2.2.2 _ _).mp (mem_filter.mp hv).2, ?_⟩, ?_⟩
    · simpa using (mem_filter.mp hv).1
    · simp

lemma cayley.bound (he : cayley R e S) (K : Finset V) (v : V) :
    ‖induced R K v‖ ≤ (S.card:ℝ) := by
  obtain ⟨g,rfl⟩ := e.surjective v
  rw [Real.norm_of_nonneg (by unfold induced; positivity), he.degree, sum_boole]
  exact_mod_cast card_filter_le _ _

lemma cayley.score_le (he : cayley R e S) : (S.card:ℝ) ∈ upperBounds (finiteScores R) := by
  rintro _ ⟨K,hK,rfl⟩
  rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr hK)]
  have h := sum_le_card_nsmul K (induced R K) (S.card:ℝ)
    (fun v _ => (Real.le_norm_self _).trans (he.bound K v))
  rwa [nsmul_eq_mul,mul_comm] at h

lemma cayley.positive_score (he : cayley R e S) (hs : S.Nonempty) :
    ∃ t ∈ finiteScores R, 0 < t := by
  obtain ⟨s,hs⟩ := hs
  let K := ({e 1,e s} : Finset V)
  have hK : K.Nonempty := ⟨e 1,by simp [K]⟩
  refine ⟨_,⟨K,hK,rfl⟩,div_pos ?_ (by exact_mod_cast card_pos.mpr hK)⟩
  apply sum_pos'
  · intro v _; unfold induced; positivity
  · refine ⟨e 1, by simp [K], ?_⟩
    have hp : (K.filter (R (e 1))).Nonempty :=
      ⟨e s, mem_filter.mpr ⟨by simp [K],(he.2.2.2 _ _).mpr (by simpa)⟩⟩
    unfold induced
    exact_mod_cast card_pos.mpr hp

lemma cayley.law_le [Countable V] (he : cayley R e S) {a : ℝ}
    (ha : a ∈ upperBounds (finiteScores R)) : a ∈ upperBounds (lawScores R e) := by
  rintro _ ⟨Ω,m,μ,C,hμ,hc,hr,ht,rfl⟩
  have hro : readable C := hr
  have hout := expected_share (μ := μ) hc hro (e 1)
    (fun K _ => induced R K (e 1)) S.card (fun _ _ _ => he.bound _ _)
  have hin := expected_share (μ := μ) hc hro (e 1)
    (induced R) S.card (fun _ w _ => he.bound _ w)
  have heq (ω : Ω) : meanCell (fun K _ => induced R K (e 1)) (C ω (e 1)) =
      induced R (C ω (e 1)) (e 1) := by
    unfold meanCell
    rw [sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ ((hc ω).card_pos _).ne']
  simp_rw [heq] at hout
  have hsend (g : G) :
      (∫ ω, share (fun K _ => induced R K (e 1)) (C ω (e 1)) (e g) ∂μ) =
      (∫ ω, share (induced R) (C ω (e 1)) (e g⁻¹) ∂μ) := by
    obtain ⟨τ,hτ,h⟩ := ht g⁻¹
    rw [← hτ.integral_comp' (fun ω => share (induced R) (C ω (e 1)) (e g⁻¹))]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    have hu : move e g⁻¹ (e g) = e 1 := by simp [move_apply]
    have hv : move e g⁻¹ (e 1) = e g⁻¹ := by simp [move_apply]
    dsimp only
    conv_rhs => rw [← hv]; enter [2, 2]; rw [← hu]
    rw [h, share, share, induced_map _ (he.move_iff _), card_map]
    simp only [mem_map_equiv,Equiv.symm_apply_apply]
    by_cases hx : e g ∈ C ω (e 1)
    · rw [ite_eq_left hx, ite_eq_left (((hc ω).mem_iff _ _).mp hx), (hc ω).2 _ _ hx]
    · rw [ite_eq_right hx, ite_eq_right (mt ((hc ω).mem_iff _ _).mpr hx)]
  have hequal : (∫ ω, induced R (C ω (e 1)) (e 1) ∂μ) =
      ∫ ω, meanCell (induced R) (C ω (e 1)) ∂μ := by
    rw [← hout.tsum_eq, ← hin.tsum_eq, ← e.tsum_eq,
      ← (Equiv.trans (Equiv.inv G) e).tsum_eq
        (fun v => ∫ ω, share (induced R) (C ω (e 1)) v ∂μ)]
    exact tsum_congr hsend
  rw [hequal]
  have hi := hro.int (μ := μ) (e 1) (meanCell (induced R)) S.card
    (fun ω => mean_bounded _ _ (fun K v _ => he.bound K v) ((hc ω).card_pos _))
  have hh := integral_mono hi (integrable_const (μ := μ) a)
    (fun ω => ha (show meanCell (induced R) (C ω (e 1)) ∈ finiteScores R from
       ⟨_,⟨_,(hc ω).1 _⟩,rfl⟩))
  simpa using hh

end FiberBound
