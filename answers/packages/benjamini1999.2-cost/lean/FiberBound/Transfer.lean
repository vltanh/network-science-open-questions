module

public import FiberBound.General

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory

namespace Bag

variable {X H : Type} [Fintype H]

def slice (K : Finset (X × H)) (x : X) : Finset H :=
  univ.filter fun a => (x,a) ∈ K

@[simp] lemma mem_slice {K : Finset (X × H)} {x : X} {a : H} :
    a ∈ slice K x ↔ (x,a) ∈ K := by simp [slice]

def value (price : Finset H → ℝ) (K : Finset (X × H)) (v : X × H) : ℝ :=
  price (slice K v.1) / (slice K v.1).card

lemma value_shift [Group X] (price : Finset H → ℝ) (x : X) (K : Finset (X × H)) (v : X × H) :
    value price (K.map (shift x).toEmbedding) (shift x v) = value price K v := by
  have hs : slice (K.map (shift x).toEmbedding) (shift x v).1 = slice K v.1 := by
    ext a
    rw [mem_slice,mem_slice]
    change shift x (v.1,a) ∈ K.map (shift x).toEmbedding ↔ _
    simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  simp only [value,hs]

lemma value_bounded (price : Finset H → ℝ) :
    ∃ z : ℝ, ∀ (K : Finset (X × H)) (v : X × H), ‖value price K v‖ ≤ z := by
  obtain ⟨z,hz⟩ := (Set.finite_range (fun C : Finset H => ‖price C / C.card‖)).bddAbove
  exact ⟨z,fun K v => hz ⟨slice K v.1,rfl⟩⟩

lemma value_bag (price : Finset H → ℝ) (K : Finset (X × H)) (x : X)
    (h : (slice K x).Nonempty) :
    (∑ a ∈ slice K x, value price K (x,a)) = price (slice K x) := by
  have hp : 0 < ((slice K x).card:ℝ) := by exact_mod_cast card_pos.mpr h
  simp only [value,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']

def pieces [One X] (c : X × H → Finset (X × H)) :=
  univ.image (fun a => c (1,a))

lemma pieces_iff [One X] {c : X × H → Finset (X × H)} (hc : cells c)
    {K : Finset (X × H)} (hk : K ∈ pieces c) :
    univ.filter (fun a => c (1,a) = K) = slice K 1 := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp hk
  ext a
  rw [mem_slice,mem_filter]
  refine ⟨fun h => ?_,fun h => ⟨mem_univ _,hc.2 _ _ h⟩⟩
  rw [← h.2]
  exact hc.1 _

lemma piece_mem [One X] {c : X × H → Finset (X × H)} (hc : cells c)
    {K : Finset (X × H)} (hk : K ∈ pieces c) (a : H) :
    (1,a) ∈ K ↔ c (1,a) = K := by
  rw [← mem_slice,← pieces_iff hc hk]
  simp

lemma sum_pieces [One X] {c : X × H → Finset (X × H)} (hc : cells c) (f : H → ℝ) :
    (∑ a, f a) = ∑ K ∈ pieces c, ∑ a ∈ slice K 1, f a := by
  rw [← sum_fiberwise_of_maps_to (t := pieces c) (g := fun a => c (1,a))
    (fun _ h => mem_image_of_mem _ h)]
  exact sum_congr rfl fun _ hk => by rw [pieces_iff hc hk]

lemma sum_values [One X] {c : X × H → Finset (X × H)} (hc : cells c)
    (price : Finset H → ℝ) :
    (∑ a, value price (c (1,a)) (1,a)) = ∑ K ∈ pieces c, price (slice K 1) := by
  rw [sum_pieces hc]
  refine sum_congr rfl fun K hk => ?_
  have hm : (slice K 1).Nonempty := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hk
    exact ⟨a,mem_slice.mpr (hc.1 _)⟩
  refine Eq.trans ?_ (value_bag price K 1 hm)
  refine sum_congr rfl fun a ha => ?_
  rw [← pieces_iff hc hk] at ha
  rw [(mem_filter.mp ha).2]

lemma sum_sizes [One X] {c : X × H → Finset (X × H)} (hc : cells c) :
    ∑ K ∈ pieces c, ((slice K 1).card:ℝ) = Fintype.card H := by
  simpa using (sum_pieces hc (fun _ => 1)).symm

/-- Transfer a per-cell budget and a per-bag packing bound to every invariant law. -/
lemma transfer [Group X] [Countable X] {G : Type} [Group G] {R : X × H → X × H → Prop}
    {e : G ≃ X × H} {S : Finset G} (he : cayley R e S)
    (ht : ∀ x : X, ∃ g, move e g = shift x)
    (price : Finset H → ℝ) (B : ℝ)
    (hcell : ∀ K : Finset (X × H), (∑ v ∈ K, induced R K v) ≤ ∑ v ∈ K, value price K v)
    (hparts : ∀ c : X × H → Finset (X × H), cells c →
      (∑ a, value price (c (1,a)) (1,a)) ≤ Fintype.card H*B)
    [Nonempty H] : B ∈ upperBounds (lawScores R e) := by
  rintro _ ⟨Ω,m,μ,C,hμ,hc,hr,hs,rfl⟩
  have hstable : stable μ C := by
    intro x
    obtain ⟨g,hg⟩ := ht x
    rw [← hg]
    exact hs g
  have hro : readable C := hr
  let f := fun (K : Finset (X × H)) v => value price K v - induced R K v
  obtain ⟨z,hz⟩ := value_bounded (X := X) price
  have hf : ∀ K v, v ∈ K → ‖f K v‖ ≤ z + S.card :=
    fun K v _ => (norm_sub_le _ _).trans (add_le_add (hz K v) (he.bound K v))
  have hshift : ∀ x K v, f (K.map (shift x).toEmbedding) (shift x v) = f K v := by
    intro x K v
    have hinv : ∀ v w, R (shift x v) (shift x w) ↔ R v w := by
      obtain ⟨g,hg⟩ := ht x
      rw [← hg]
      exact he.move_iff g
    unfold f
    rw [value_shift,induced_map _ hinv]
  have hpos : 0 ≤ ∑ a : H, ∫ ω, f (C ω (1,a)) (1,a) ∂μ := by
    rw [average_fiber hc hro hstable f hshift _ hf]
    refine sum_nonneg fun a _ => integral_nonneg fun ω => ?_
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    dsimp [f]
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (hcell _)
  have ints (a : H) : Integrable (fun ω => value price (C ω (1,a)) (1,a)) μ :=
    hro.int _ (fun K => value price K (1,a)) z (fun _ => hz _ _)
  have hi (a : H) : Integrable (fun ω => induced R (C ω (1,a)) (1,a)) μ :=
    hro.int _ (fun K => induced R K (1,a)) _ (fun _ => he.bound _ _)
  have hsum (a : H) : (∫ ω, f (C ω (1,a)) (1,a) ∂μ) =
      (∫ ω, value price (C ω (1,a)) (1,a) ∂μ) -
      (∫ ω, induced R (C ω (1,a)) (1,a) ∂μ) := integral_sub (ints a) (hi a)
  simp_rw [hsum] at hpos
  rw [sum_sub_distrib,sub_nonneg] at hpos
  have hdeg (a : H) : (∫ ω, induced R (C ω (1,a)) (1,a) ∂μ) =
      (∫ ω, induced R (C ω (e 1)) (e 1) ∂μ) := by
    let g := e.symm (1,a)
    have hg : move e g (e 1) = (1,a) := by simp [move_apply,g]
    obtain ⟨τ,hτ,h⟩ := hs g
    rw [← hτ.integral_comp' (fun ω => induced R (C ω (1,a)) (1,a))]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    dsimp only
    rw [← hg, h, induced_map _ (he.move_iff g)]
  simp_rw [hdeg] at hpos
  rw [sum_const,card_univ,nsmul_eq_mul] at hpos
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card H from by exact_mod_cast Fintype.card_pos)
  refine hpos.trans ?_
  rw [← integral_finsetSum _ (fun a _ => ints a)]
  have hb := integral_mono (integrable_finsetSum _ (fun a _ => ints a))
    (integrable_const (μ := μ) (Fintype.card H * B)) (fun ω => hparts _ (hc ω))
  simpa using hb

end Bag

end FiberBound
