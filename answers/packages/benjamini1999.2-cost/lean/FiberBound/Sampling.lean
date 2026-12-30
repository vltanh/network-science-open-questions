module

public import FiberBound.Priorities

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory

variable {G V : Type} [Group G]

/-- Translates of the finite set K which contain v. -/
def centers (e : G ≃ V) (K : Finset V) (v : V) : Finset G :=
  K.map (e.symm.trans ((Equiv.inv G).trans (Equiv.mulLeft (e.symm v)))).toEmbedding

@[simp] lemma mem_centers (e : G ≃ V) (K : Finset V) (v : V) (t : G) :
    t ∈ centers e K v ↔ e (t⁻¹ * e.symm v) ∈ K := by
  rw [centers, mem_map_equiv]
  simp

@[simp] lemma card_centers (e : G ≃ V) (K : Finset V) (v : V) :
    (centers e K v).card = K.card := card_map _

lemma centers_move (e : G ≃ V) (K : Finset V) (v : V) (g : G) :
    centers e K (move e g v) = (centers e K v).map (Equiv.mulLeft g).toEmbedding := by
  ext t
  simp [mem_map_equiv,move,mul_assoc]

variable (e : G ≃ V) {K : Finset V} (hk : K.Nonempty)

def envelope (K : Finset V) (v : V) : Finset V :=
  ((centers e K v) ×ˢ K).image fun p => move e p.1 p.2

def sample (K : Finset V) (ω : G → ℝ) (v : V) : Finset V :=
  (envelope e K v).filter fun w => picked (centers e K v) ω = picked (centers e K w) ω

include hk in
lemma mem_sample (ω : G → ℝ) (v w : V) :
    w ∈ sample e K ω v ↔ picked (centers e K v) ω = picked (centers e K w) ω := by
  rw [sample, mem_filter, and_iff_right_of_imp]
  intro h
  have hne : (centers e K v).Nonempty := card_pos.mp (by simpa using card_pos.mpr hk)
  obtain ⟨t,ht⟩ := picked_nonempty hne ω
  have hv := (mem_picked.mp ht).1
  rw [h] at ht
  have hw := (mem_centers _ _ _ _).mp (mem_picked.mp ht).1
  exact mem_image.mpr ⟨(t,e (t⁻¹*e.symm w)),mem_product.mpr ⟨hv,hw⟩,by simp [move_apply]⟩

include hk in
lemma sample_cells (ω : G → ℝ) : cells (sample e K ω) := by
  refine ⟨fun v => (mem_sample e hk _ _ _).mpr rfl,fun v w h => ?_⟩
  ext x
  simp only [mem_sample e hk] at h ⊢
  rw [h]

include hk in
lemma sample_equiv (g : G) (ω : G → ℝ) (v : V) :
    sample e K (actOnLabels (Equiv.mulLeft g) ω) (move e g v) =
      (sample e K ω v).map (move e g).toEmbedding := by
  ext w
  obtain ⟨u,rfl⟩ := (move e g).surjective w
  simp only [mem_map_equiv,Equiv.symm_apply_apply,mem_sample e hk,centers_move,picked_map]
  exact (Finset.map_injective _).eq_iff

include hk in
lemma sample_readable : readable (sample e K) := by
  intro v B
  let W := envelope e K v
  have hsub (ω : G → ℝ) : sample e K ω v ⊆ W := filter_subset _ _
  have hm (w : V) : Measurable fun ω => w ∈ sample e K ω v := by
    simp only [mem_sample e hk]
    refine bounded_eq (centers e K v ∪ centers e K w) _ _ ?_
      (measurable_pick_mem _) (measurable_pick_mem _)
    intro ω
    exact ⟨fun i hi => mem_union_left _ (mem_picked.mp hi).1,
      fun i hi => mem_union_right _ (mem_picked.mp hi).1⟩
  let P := W.powerset.filter fun F => F ∈ B
  have he : {ω | sample e K ω v ∈ B} = ⋃ F ∈ P, {ω | sample e K ω v = F} := by
    ext ω
    simp [P,hsub]
  rw [he]
  refine Finset.measurableSet_biUnion P fun F hF => measurableSet_setOfPred.mpr ?_
  exact bounded_eq W (fun ω => sample e K ω v) (fun _ => F)
    (fun ω => ⟨hsub ω, mem_powerset.mp (mem_filter.mp hF).1⟩) hm (fun _ => measurable_const)

/-- The overlaps count the internal edges in each direction. -/
def overlap (K : Finset V) (s : G) : ℝ :=
  (centers e K (e 1) ∩ centers e K (e s)).card

lemma overlap_eq (K : Finset V) (s : G) :
    overlap e K s = ∑ v ∈ K, if e (e.symm v * s) ∈ K then (1:ℝ) else 0 := by
  rw [overlap,sum_boole]
  congr 1
  refine card_bij (fun t _ => e t⁻¹) ?_ ?_ ?_
  · intro t ht
    simpa using ht
  · intro u _ t _ h
    exact inv_injective (e.injective h)
  · intro v hv
    exact ⟨(e.symm v)⁻¹, by simpa using hv, by simp⟩

lemma overlap_le (K : Finset V) (s : G) : overlap e K s ≤ K.card := by
  have h : (centers e K (e 1) ∩ centers e K (e s)).card ≤ (centers e K (e 1)).card :=
    card_le_card inter_subset_left
  rw [card_centers] at h
  unfold overlap
  exact_mod_cast h

lemma sum_overlap {S : Finset G} {R : V → V → Prop} (he : cayley R e S) (K : Finset V) :
    ∑ s ∈ S, overlap e K s = ∑ v ∈ K, induced R K v := by
  simp_rw [overlap_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simpa using (he.degree K (e.symm v)).symm

include hk in
lemma retained (s : G) :
    overlap e K s / (2*K.card-overlap e K s) ≤
      ∫ ω, (if e s ∈ sample e K ω (e 1) then (1:ℝ) else 0) ∂priorities G := by
  let A := centers e K (e 1)
  let B := centers e K (e s)
  have hx : 2*K.card-overlap e K s = ((A ∪ B).card:ℝ) := by
    have h : ((A ∪ B).card:ℝ) + (A ∩ B).card = A.card + (B.card:ℝ) := by
      exact_mod_cast card_union_add_card_inter A B
    unfold overlap
    dsimp [A,B] at h ⊢
    rw [card_centers,card_centers] at h
    linarith
  have hi := (sample_readable e hk).int (μ := priorities G) (e 1)
    (fun F => if e s ∈ F then 1 else 0) 1 (fun _ => by split <;> simp)
  have hp := integral_mono
    (integrable_finsetSum (A ∩ B) (fun i _ => wins_int (A ∪ B) i)) hi
    (fun ω => by simpa only [mem_sample e hk] using win_bound A B ω)
  rw [integral_finsetSum _ (fun i _ => wins_int (A ∪ B) i)] at hp
  have hw (i : G) (hi : i ∈ A ∩ B) :
      (∫ ω, wins (A ∪ B) i ω ∂priorities G) = 1/((A ∪ B).card:ℝ) :=
    wins_mean (mem_union_left _ (mem_inter.mp hi).1)
  rw [sum_congr rfl hw,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at hp
  rw [hx]
  exact hp

omit [Group G] in
lemma convex_bound (S : Finset G) (hs : S.Nonempty) (x : G → ℝ) (n t : ℝ)
    (hn : 0 < n) (ht : t ≤ S.card) (hx : ∀ s ∈ S, x s ≤ n)
    (hm : ∑ s ∈ S, x s = t*n) :
    S.card * t / (2*S.card-t) ≤ ∑ s ∈ S, x s/(2*n-x s) := by
  have hd : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  let c := t*n / S.card
  have hc : c ≤ n := (div_le_iff₀ hd).mpr (by nlinarith)
  have hd' : 0 < 2*S.card-t := by linarith
  have hc' : 0 < 2*n-c := by linarith
  calc
    _ = ∑ s ∈ S, (2*n*x s-c^2)/(2*n-c)^2 := by
      rw [← sum_div,sum_sub_distrib,← mul_sum,hm,sum_const,nsmul_eq_mul]
      rw [div_eq_div_iff hd'.ne' (pow_ne_zero _ hc'.ne')]
      unfold c
      field_simp
    _ ≤ _ := by
      apply sum_le_sum
      intro s hs'
      rw [div_le_div_iff₀ (pow_pos hc' 2) (by linarith [hx s hs'])]
      nlinarith [mul_nonneg hn.le (sq_nonneg (x s - c))]

/-- Proposition 10 `prop:translateBound`.
Minimum-priority translates give an invariant partition from a finite score. -/
theorem translateBound {G V : Type} [Group G] (R : V → V → Prop) (e : G ≃ V)
    (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (t : ℝ) (ht : t ∈ finiteScores R) :
    ∃ b ∈ lawScores R e, S.card * t / (2*S.card-t) ≤ b := by
  obtain ⟨K,hK,h⟩ := ht
  have ht : t ≤ S.card := he.score_le ⟨K,hK,h⟩
  have hn : 0 < (K.card:ℝ) := by exact_mod_cast card_pos.mpr hK
  refine ⟨_,⟨G → ℝ,inferInstance, priorities G, sample e K, inferInstance,
    sample_cells e hK, sample_readable e hK, fun g =>
      ⟨_, priority_move (Equiv.mulLeft g),sample_equiv e hK g⟩, rfl⟩, ?_⟩
  have hm : ∑ s ∈ S, overlap e K s = t*K.card := by
    rw [sum_overlap e he]
    exact ((eq_div_iff hn.ne').mp h).symm
  refine (convex_bound S hs _ _ _ hn ht (fun s _ => overlap_le e K s) hm).trans ?_
  have hi (s : G) (_ : s ∈ S) :
      Integrable (fun ω => if e s ∈ sample e K ω (e 1) then (1:ℝ) else 0)
        (priorities G) :=
    (sample_readable e hK).int (e 1) (fun F => if e s ∈ F then 1 else 0)
      1 (fun _ => by split <;> simp)
  simp_rw [he.degree, one_mul]
  rw [integral_finsetSum S hi]
  exact sum_le_sum fun s _ => retained e hK s

end FiberBound
