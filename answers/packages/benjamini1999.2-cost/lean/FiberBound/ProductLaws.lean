module

public import FiberBound.Clique

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Clique

open MeasureTheory

variable {V G H : Type} [Group G] [Group H] [Fintype H]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

omit [Fintype H] in
lemma move_pair (g : G) (h : H) (v : V) (z : H) :
    move (chart e H) (g,h) (v,z) = (move e g v,h*z) := rfl

lemma move_full (g : G) (h : H) (K : Finset V) :
    K.map (move e g).toEmbedding ×ˢ univ =
      (K ×ˢ univ).map (move (chart e H) (g,h)).toEmbedding := by
  ext p
  obtain ⟨⟨v,z⟩,rfl⟩ := (move (chart e H) (g,h)).surjective p
  simp only [mem_map_equiv,Equiv.symm_apply_apply]
  simp [move_pair]

omit [Fintype H] in
lemma move_layer (g : G) (K : Finset (V × H)) :
    layer (K.map (move (chart e H) (g,1)).toEmbedding) 1 =
      (layer K 1).map (move e g).toEmbedding := by
  ext v
  obtain ⟨u,rfl⟩ := (move e g).surjective v
  have heq : (move e g u,(1:H)) = move (chart e H) (g,1) (u,1) := by simp [move_pair]
  rw [mem_layer,heq,mem_map_equiv,Equiv.symm_apply_apply,
    mem_map_equiv,Equiv.symm_apply_apply,mem_layer]

lemma lower_law (he : cayley R e S) (k : ℕ) (hk : Fintype.card H = k+1)
    {b : ℝ} (hb : b ∈ lawScores R e) :
    b + k ∈ lawScores (adj R) (chart e H) := by
  obtain ⟨Ω,m,μ,C,hμ,hc,hr,hs,rfl⟩ := hb
  let D (ω : Ω) (p : V × H) := C ω p.1 ×ˢ (univ : Finset H)
  refine ⟨Ω,m,μ,D,hμ,?_,?_,?_,?_⟩
  · intro ω
    exact ⟨fun p => mem_product.mpr ⟨(hc ω).1 _,mem_univ _⟩,fun v w h =>
      by simp only [D,(hc ω).2 _ _ (mem_product.mp h).1]⟩
  · exact fun p B => hr p.1 ((fun K => K ×ˢ univ) ⁻¹' B)
  · rintro ⟨g,h⟩
    obtain ⟨τ,ht,hd⟩ := hs g
    refine ⟨τ,ht,?_⟩
    rintro ω ⟨v,z⟩
    simp only [move_pair,D,hd]
    exact move_full _ _ _
  · change _ = ∫ ω, induced (adj R) (C ω (e 1) ×ˢ (univ : Finset H)) (e 1,1) ∂μ
    simp_rw [degree_full he _ _ ((hc _).1 _) _ k hk]
    have hi := (show readable C from hr).int (μ := μ) (e 1)
      (fun K => induced R K (e 1)) _ (fun _ => he.bound _ _)
    rw [integral_add hi (integrable_const _)]
    simp

lemma upper_law (he : cayley R e S) (k : ℕ) (hk : Fintype.card H = k+1)
    {b : ℝ} (hb : b ∈ upperBounds (lawScores R e)) :
    b+k ∈ upperBounds (lawScores (adj R) (chart e H)) := by
  rintro _ ⟨Ω,m,μ,D,hμ,hc,hr,hs,rfl⟩
  let C (ω : Ω) (v : V) := layer (D ω (v,1)) 1
  have hc' (ω : Ω) : cells (C ω) := by
    refine ⟨fun v => mem_layer.mpr ((hc ω).1 _),fun v w h => ?_⟩
    simp only [C,(hc ω).2 _ _ (mem_layer.mp h)]
  have hr' : readable C := fun v B => hr (v,1) ((fun K => layer K 1) ⁻¹' B)
  have h : (∫ ω, induced R (C ω (e 1)) (e 1) ∂μ) ∈ lawScores R e := by
    refine ⟨Ω,m,μ,C,hμ,hc',hr',?_,rfl⟩
    intro g
    obtain ⟨τ,ht,hd⟩ := hs (g,1)
    refine ⟨τ,ht,fun ω v => ?_⟩
    have hw : (move e g v,(1:H)) = move (chart e H) (g,1) (v,1) := by simp [move_pair]
    dsimp only [C]
    rw [hw,hd,move_layer]
  have hi := hr'.int (μ := μ) (e 1)
    (fun K => induced R K (e 1)) _ (fun _ => he.bound _ _)
  have hj := (show readable D from hr).int (μ := μ) (e 1,1)
    (fun K => induced (adj R) K (e 1,1)) _ (fun _ => (model he H).bound _ _)
  have hmono := integral_mono hj (hi.add (integrable_const (k:ℝ)))
    (fun ω => degree_le he (D ω (e 1,1)) _ _ k hk)
  simp only [Pi.add_apply] at hmono
  rw [integral_add hi (integrable_const _)] at hmono
  simp only [integral_const,probReal_univ,one_smul] at hmono
  exact hmono.trans (add_le_add (hb h) le_rfl)

lemma law_limit (he : cayley R e S) (k : ℕ) (hk : Fintype.card H = k+1)
    {b : ℝ} (hb : IsLUB (lawScores R e) b) :
    IsLUB (lawScores (adj R) (chart e H)) (b+k) := by
  refine ⟨upper_law he k hk hb.1,fun y hy => ?_⟩
  rw [← le_sub_iff_add_le]
  exact hb.2 (fun _ ht => le_sub_iff_add_le.mpr (hy (lower_law he k hk ht)))

end Clique

end FiberBound
