module

public import FactorObstructions.Blocks

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {R T : Finset V}

lemma outer (hs : S ∈ G.blocks) (hv : v ∉ S) :
    ∃ R, S ⊆ R ∧ v ∉ R ∧ (G.cut R).card ≤ 1 := by
  obtain ⟨u,hu⟩ := blocks_nonempty hs
  have hn : G.block u ≠ G.block v := by
    rw [← blocks_eq hs hu]
    exact fun h => hv (h.symm ▸ G.block_self v)
  obtain ⟨R,hc,hr,hv⟩ := different hn
  exact ⟨R,fun _ hx => (same_side hs hu hx hc).mp hr,hv,hc⟩

lemma patch (hc : (G.cut R).card ≤ 1) (T : Finset V) :
    ∃ U, (∀ v ∈ R, v ∈ U ↔ v ∈ T) ∧ G.cut U ⊆ G.cut T ∩ G.inside R := by
  obtain ⟨c,hc'⟩ : ∃ c : Prop, ∀ e ∈ G.cut R,
      (G.left e ∈ R → (G.left e ∈ T ↔ c)) ∧
      (G.right e ∈ R → (G.right e ∈ T ↔ c)) := by
    rcases (G.cut R).eq_empty_or_nonempty with h|⟨a,ha⟩
    · exact ⟨False,by simp [h]⟩
    refine ⟨(G.left a ∈ R ∧ G.left a ∈ T) ∨ (G.right a ∈ R ∧ G.right a ∈ T),?_⟩
    intro e he
    obtain rfl := card_le_one.mp hc e he a ha
    have hh := mem_cut.mp he
    unfold crosses at hh
    tauto
  let U := univ.filter fun v => (v ∈ R ∧ v ∈ T) ∨ (v ∉ R ∧ c)
  have hu (v) : v ∈ U ↔ (v ∈ R ∧ v ∈ T) ∨ (v ∉ R ∧ c) := by simp [U]
  refine ⟨U,fun v hv => by simp [hu,hv],?_⟩
  intro e he
  have hh := mem_cut.mp he
  simp only [crosses,hu] at hh
  rw [mem_inter,mem_cut,crosses,mem_inside]
  by_cases hl : G.left e ∈ R <;> by_cases hr : G.right e ∈ R
  · exact ⟨by tauto,hl,hr⟩
  · have h := hc' e (mem_cut.mpr (fun h => hr (h.mp hl)))
    tauto
  · have h := hc' e (mem_cut.mpr (fun h => hl (h.mpr hr)))
    tauto
  tauto

lemma cheapest (hs : S ∈ G.blocks) (T : Finset V) :
    ∃ U, (∀ v ∈ S, v ∈ U ↔ v ∈ T) ∧ G.cut U ⊆ G.inside S := by
  let F := (univ : Finset V).powerset.filter fun U => ∀ v ∈ S, v ∈ U ↔ v ∈ T
  have hF (U : Finset V) : U ∈ F ↔ ∀ v ∈ S, v ∈ U ↔ v ∈ T := by simp [F]
  obtain ⟨U,hU,hmin⟩ := exists_min_image F (fun U => (G.cut U).card)
    ⟨T,(hF T).mpr fun _ _ => Iff.rfl⟩
  have h := (hF _).mp hU
  refine ⟨U,h,fun e he => ?_⟩
  by_contra hn
  obtain ⟨v,hv,hx⟩ : ∃ v, v ∉ S ∧ G.hits v e := by
    by_cases hl : G.left e ∈ S
    · exact ⟨_,fun hr => hn (mem_inside.mpr ⟨hl,hr⟩),.inr rfl⟩
    exact ⟨_,hl,.inl rfl⟩
  obtain ⟨R,hR,hv',hc⟩ := outer hs hv
  obtain ⟨Z,hZ,hc'⟩ := patch hc U
  have hm := hmin Z ((hF Z).mpr fun w hw => (hZ w (hR hw)).trans (h w hw))
  have hsub : G.cut Z ⊂ G.cut U := by
    apply (ssubset_iff_of_subset (hc'.trans inter_subset_left)).mpr
    refine ⟨e,he,fun hh => ?_⟩
    obtain ⟨hl,hr⟩ := mem_inside.mp (mem_inter.mp (hc' hh)).2
    rcases hx with h|h
    · exact hv' (h ▸ hl)
    exact hv' (h ▸ hr)
  exact not_lt.mpr hm (card_lt_card hsub)

end FactorObstructions.Graph
