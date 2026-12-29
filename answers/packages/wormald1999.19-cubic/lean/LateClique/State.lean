module

public import LateClique.StateDefs
public import LateClique.Incidence
public import LateClique.Run

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {m k d j : ℕ} {E U : EdgeSet k} {R : Finset (Fin m)}
  {G : Graph (Fin k ⊕ Fin m)} {x y : Fin k} {v w : Fin m}


lemma LastState.inner_degree (hg : LastState d E U R G) (he : Target d E) (x : Fin k) :
    deg G (inl x) = #(star (E \ U) x) := by
  let f (p : Fin k × Fin k) := if x = p.1 then p.2 else p.1
  let g (y : Fin k) := if x < y then (x,y) else (y,x)
  have h (p : Fin k × Fin k) (hp : p ∈ star (E \ U) x) :
      p.1 < p.2 ∧ (x = p.1 ∨ x = p.2) := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact ⟨he.1 p (mem_sdiff.mp h1).1,h2⟩
  have hfg (p) (hp : p ∈ star (E \ U) x) : g (f p) = p := by
    obtain ⟨hlt,hx|hx⟩ := h p hp
    · simp [f,g,hx,hlt]
    simp [f,g,hx,hlt.ne',not_lt_of_ge hlt.le]
  symm
  apply card_bij (fun p _ => inl (f p))
  · intro p hp
    rw [mem_neighbors]
    have h0 := (mem_filter.mp hp).1
    obtain ⟨hlt,hx|hx⟩ := h p hp
    · rw [show f p = p.2 by simp [f,hx],hx]
      exact (hg.inside _ _ hlt).mpr h0
    rw [show f p = p.1 by simp [f,hx,hlt.ne'],hx]
    exact hg.valid.simple.2 _ _ ((hg.inside _ _ hlt).mpr h0)
  · intro p hp q hq heq
    exact (hfg p hp).symm.trans <| (congrArg g (inl.inj heq)).trans (hfg q hq)
  · intro z hz
    rw [mem_neighbors] at hz
    cases z with
    | inr v => exact False.elim (hg.separated _ _ hz)
    | inl y =>
      have hne : x ≠ y := by rintro rfl; exact hg.valid.simple.1 _ hz
      rcases lt_or_gt_of_ne hne with hxy|hyx
      · exact ⟨(x,y),mem_filter.mpr ⟨(hg.inside x y hxy).mp hz,Or.inl rfl⟩,
          by simp [f]⟩
      exact ⟨(y,x),mem_filter.mpr ⟨(hg.inside y x hyx).mp
        (hg.valid.simple.2 _ _ hz),Or.inr rfl⟩,by simp [f,hne]⟩

lemma LastState.inner_deficit (hg : LastState d E U R G) (he : Target d E) (hu : U ⊆ E)
    (x : Fin k) : deg G (inl x) + #(star U x) = d := by
  have h : star (E \ U) x = star E x \ star U x := by
    ext p
    simp [star]
    tauto
  have hsub : star U x ⊆ star E x := filter_subset_filter _ hu
  rw [hg.inner_degree he,h,card_sdiff_add_card_eq_card hsub,he.2]

lemma LastState.inner_active (hg : LastState d E U R G) (he : Target d E) (hu : U ⊆ E)
    (x : Fin k) : deg G (inl x) < d ↔ x ∈ support U := by
  have h := hg.inner_deficit he hu x
  simp only [support,mem_filter,mem_univ,true_and,← card_pos]
  omega

lemma LastState.outer_active (hg : LastState d E U R G) (v : Fin m) :
    deg G (inr v) < d ↔ v ∈ R := by
  have h := hg.deficit v
  by_cases hv : v ∈ R <;> simp [hv] at h ⊢ <;> omega

lemma LastState.inner_option (hg : LastState d E U R G) (he : Target d E) (hu : U ⊆ E)
    (hxy : x < y) :
    (inl x,inl y) ∈ options d univ G ↔ (x,y) ∈ insidePairs E U := by
  simp [mem_options,hg.inner_active he hu,hg.inside x y hxy,insidePairs,hxy,hxy.ne,and_assoc]

lemma LastState.mixed_option (hg : LastState d E U R G) (he : Target d E) (hu : U ⊆ E)
    (x : Fin k) (v : Fin m) :
    (inl x,inr v) ∈ options d univ G ↔ x ∈ support U ∧ v ∈ R := by
  simp [mem_options,hg.inner_active he hu,hg.outer_active,hg.separated]

def outerOptions (R : Finset (Fin m)) := (R ×ˢ R).filter fun p => p.1 ≠ p.2

lemma outer_iff : (v,w) ∈ outerOptions R ↔ v ∈ R ∧ w ∈ R ∧ v ≠ w := by
  simp [outerOptions,and_assoc]

lemma LastState.outer_option (hg : LastState d E U R G) (v w : Fin m) :
    (inr v,inr w) ∈ options d univ G ↔ (v,w) ∈ outerOptions R := by
  simp only [mem_options,mem_univ,true_and,hg.outer_active,outer_iff,inr.injEq,ne_eq]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,
    fun h => ⟨h.1,h.2.1,h.2.2,hg.independent _ h.1 _ h.2.1⟩⟩

end LateClique
