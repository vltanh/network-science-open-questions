module

public import FiberBound.Merging
public import FiberBound.Main

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory Relation

variable {V G Ω : Type} [Group G]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

lemma cayley.infinite (he : cayley R e S) {a : ℝ}
    (ha : IsLUB (finiteScores R) a) (h : a < S.card) : Infinite V := by
  refine ⟨fun hf => ?_⟩
  let : Fintype V := Fintype.ofFinite _
  let : Nonempty V := ⟨e 1⟩
  have hv : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  have hd (v : V) : induced R univ v = S.card := by
    obtain ⟨g,rfl⟩ := e.surjective v
    simp [he.degree]
  refine h.not_ge (ha.1 ⟨univ,univ_nonempty,?_⟩)
  simp [hd,mul_div_cancel_left₀ _ hv.ne']

lemma bond_lub [Countable V] (he : cayley R e S) {b : ℝ} (hb : IsLUB (lawScores R e) b) :
    IsLUB (bondScores R e S) b := by
  obtain ⟨h₁,h₂⟩ := completion R e S he
  refine ⟨fun c hc => ?_,fun a ha => hb.2 (fun _ hz => ha (h₁ hz))⟩
  obtain ⟨d,hd,hcd⟩ := h₂ c hc
  exact hcd.trans (hb.1 hd)

/-- Equation (7) `thm:degreeFour`.
A Cayley graph of degree four has bond threshold 28/9 and finite-set threshold 16/5. -/
theorem degreeFour :
    ∃ (V G : Type) (_ : Countable V) (_ : Infinite V) (_ : Group G)
      (R : V → V → Prop) (e : G ≃ V) (S : Finset G), cayley R e S ∧ S.card = 4 ∧
      IsGLB (boundaryRatios e S) (4/5) ∧ IsLUB (finiteScores R) (16/5) ∧
      IsLUB (bondScores R e S) (28/9) ∧ 28/9 ∉ bondScores R e S ∧
      28/9 < (S.card:ℝ) - 4/5 := by
  let H := Multiplicative (ZMod 3)
  have hH : Fintype.card H = 2+1 := by simp [H,ZMod.card]
  obtain ⟨G,g,e,S,a,b,he,hS,ha,hb,_,_,_,had,rfl,rfl⟩ := strictGap H 2 le_rfl hH
  have hR : cayley linked e S := ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1⟩
  let : Countable (Base H) := base_countable H
  let : Infinite (Vertex H) := hR.infinite ha had
  norm_num [finiteMeans,invariantMeans] at ha hb hS
  have hi := (isoperimetry _ _ _ hR _).mp ha
  rw [hS] at hi
  norm_num at hi
  have hl := bond_lub hR hb
  refine ⟨Vertex H,G,inferInstance,inferInstance,g,linked,e,S,hR,hS,hi,ha,hl,?_,?_⟩
  · intro hp
    obtain ⟨c,hc,h⟩ := nonattainment _ _ _ hR _ hp
    exact h.not_ge (hl.1 hc)
  · rw [hS]; norm_num

end FiberBound
