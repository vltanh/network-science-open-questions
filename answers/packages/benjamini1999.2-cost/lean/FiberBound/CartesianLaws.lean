module

public import FiberBound.CartesianFinite
public import FiberBound.Components
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory

namespace Cartesian

variable {V W G H : Type} [Group G] [Group H]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}
variable {U : W → W → Prop} {f : H ≃ W} {T : Finset H}

/-- Restrict a jointly invariant partition to a slice on which the first group acts. -/
lemma restrict {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : V → V → Prop) (e : G ≃ V) (f : H ≃ W) (embed : V → W) (lift : G → H)
    (hm : ∀ g v, embed (move e g v) = move f (lift g) (embed v))
    (sub : Finset W → Finset V) (hsub : ∀ K v, v ∈ sub K ↔ embed v ∈ K)
    {D : Ω → W → Finset W} (hc : ∀ ω, cells (D ω)) (hr : readable D)
    (hs : ∀ h : H, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
      ∀ ω v, D (τ ω) (move f h v) = (D ω v).map (move f h).toEmbedding) :
    (∫ ω, induced R (sub (D ω (embed (e 1)))) (e 1) ∂μ) ∈ lawScores R e := by
  let C (ω : Ω) (v : V) := sub (D ω (embed v))
  refine ⟨Ω,inferInstance,μ,C,inferInstance,?_,?_,?_,rfl⟩
  · intro ω
    refine ⟨fun v => (hsub _ _).mpr ((hc ω).1 _),fun v w h => ?_⟩
    simp only [C,(hc ω).2 _ _ ((hsub _ _).mp h)]
  · exact fun v E => hr (embed v) (sub ⁻¹' E)
  · intro g
    obtain ⟨τ,hτ,hg⟩ := hs (lift g)
    refine ⟨τ,hτ,fun ω v => ?_⟩
    ext w
    obtain ⟨u,rfl⟩ := (move e g).surjective w
    simp only [C,hm,hg,hsub,mem_map_equiv,Equiv.symm_apply_apply]

lemma move_pair (e : G ≃ V) (f : H ≃ W) (g : G) (h : H) (v : V) (w : W) :
    move (e.prodCongr f) (g,h) (v,w) = (move e g v,move f h w) := rfl

lemma move_rect (e : G ≃ V) (f : H ≃ W) (g : G) (h : H) (K : Finset V) (L : Finset W) :
    K.map (move e g).toEmbedding ×ˢ L.map (move f h).toEmbedding =
      (K ×ˢ L).map (move (e.prodCongr f) (g,h)).toEmbedding := by
  ext p
  obtain ⟨⟨v,w⟩,rfl⟩ := (move (e.prodCongr f) (g,h)).surjective p
  rw [mem_map_equiv,Equiv.symm_apply_apply,move_pair]
  simp

/-- The row and column of the root cell have invariant finite-cell laws on the factors. -/
lemma law_upper (he : cayley R e S) (hf : cayley U f T) {b d : ℝ}
    (hb : b ∈ upperBounds (lawScores R e)) (hd : d ∈ upperBounds (lawScores U f)) :
    b+d ∈ upperBounds (lawScores (adj R U) (e.prodCongr f)) := by
  rintro _ ⟨Ω,m,μ,D,hμ,hc,hr,hs,rfl⟩
  have hr' : readable D := hr
  let root := (e 1,f 1)
  have h₁ := hb (restrict R e (e.prodCongr f) (fun v => (v,f 1)) (fun g => (g,1))
    (by intro g v; simp [move_apply]) (fun K => row K (f 1))
    (fun _ _ => mem_row) hc hr' hs)
  have h₂ := hd (restrict U f (e.prodCongr f) (fun w => (e 1,w)) (fun h => (1,h))
    (by intro h w; simp [move_apply]) (fun K => col K (e 1))
    (fun _ _ => mem_col) hc hr' hs)
  have h₃ := hr'.int (μ := μ) root (fun K => induced R (row K (f 1)) (e 1)) _
    (fun _ => he.bound _ _)
  have h₄ := hr'.int (μ := μ) root (fun K => induced U (col K (e 1)) (f 1)) _
    (fun _ => hf.bound _ _)
  change (∫ ω, induced (adj R U) (D ω root) (e 1,f 1) ∂μ) ≤ b+d
  simp_rw [degree he hf]
  rw [integral_add h₃ h₄]
  exact add_le_add h₁ h₂

/-- Independent partitions give rectangular cells and additive expected degrees. -/
lemma law_lower [Countable V] [Countable W] (he : cayley R e S) (hf : cayley U f T)
    {b d : ℝ} (hb : b ∈ lawScores R e) (hd : d ∈ lawScores U f) :
    b+d ∈ lawScores (adj R U) (e.prodCongr f) := by
  obtain ⟨Ω,m,μ,C,hμ,hc,hr,hs,rfl⟩ := hb
  obtain ⟨Y,n,ν,D,hν,hd,ht,hu,rfl⟩ := hd
  have hr' : readable C := hr
  have ht' : readable D := ht
  let P (z : Ω × Y) (p : V × W) := C z.1 p.1 ×ˢ D z.2 p.2
  refine ⟨Ω × Y,inferInstance,μ.prod ν,P,inferInstance,?_,?_,?_,?_⟩
  · intro z
    refine ⟨fun p => mem_product.mpr ⟨(hc z.1).1 _,(hd z.2).1 _⟩,fun p q h => ?_⟩
    simp only [P,(hc z.1).2 _ _ (mem_product.mp h).1,(hd z.2).2 _ _ (mem_product.mp h).2]
  · refine readable_of_mem (C := P) fun p q => ?_
    simp only [P,mem_product]
    exact ((readable_mem hr' p.1 q.1).comp measurable_fst).and
      ((readable_mem ht' p.2 q.2).comp measurable_snd)
  · rintro ⟨g,h⟩
    obtain ⟨τ,hτ,hg⟩ := hs g
    obtain ⟨σ,hσ,hh⟩ := hu h
    refine ⟨τ.prodCongr σ,hτ.prod hσ,?_⟩
    rintro ⟨ω,y⟩ ⟨v,w⟩
    change C (τ ω) (move e g v) ×ˢ D (σ y) (move f h w) = _
    rw [hg,hh]
    exact move_rect _ _ _ _ _ _
  · have hi := hr'.int (μ := μ) (e 1) (fun K => induced R K (e 1)) _
      (fun _ => he.bound _ _)
    have hj := ht'.int (μ := ν) (f 1) (fun K => induced U K (f 1)) _
      (fun _ => hf.bound _ _)
    change _ = ∫ z, induced (adj R U) (C z.1 (e 1) ×ˢ D z.2 (f 1)) (e 1,f 1) ∂μ.prod ν
    simp_rw [degree_rect he hf ((hc _).1 _) ((hd _).1 _)]
    rw [integral_add (hi.comp_fst ν) (hj.comp_snd μ),
      integral_fun_fst (fun ω => induced R (C ω (e 1)) (e 1)),
      integral_fun_snd (fun y => induced U (D y (f 1)) (f 1)),
      probReal_univ,one_smul,probReal_univ,one_smul]

lemma law_lub [Countable V] [Countable W] (he : cayley R e S) (hf : cayley U f T)
    {b d : ℝ} (hb : IsLUB (lawScores R e) b) (hd : IsLUB (lawScores U f) d) :
    IsLUB (lawScores (adj R U) (e.prodCongr f)) (b+d) :=
  sum_lub hb hd (law_upper he hf hb.1 hd.1) (fun _ hx _ hy => law_lower he hf hx hy)

lemma partition_lub [Countable V] (he : cayley R e S) {b : ℝ} (hb : IsLUB (bondScores R e S) b) :
    IsLUB (lawScores R e) b := by
  obtain ⟨h₁,h₂⟩ := completion R e S he
  refine ⟨fun _ hc => hb.1 (h₁ hc),fun z hz => hb.2 fun c hc => ?_⟩
  obtain ⟨d,hd,hcd⟩ := h₂ c hc
  exact hcd.trans (hz hd)

end Cartesian
end FiberBound
