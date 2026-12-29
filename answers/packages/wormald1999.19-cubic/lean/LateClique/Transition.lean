module

public import LateClique.State

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {m k d j : ℕ} {E U : EdgeSet k} {R : Finset (Fin m)}
  {G : Graph (Fin k ⊕ Fin m)} {x y : Fin k} {v w : Fin m}


lemma LastState.right_move (hg : LastState d E U R G) (hp : (v,w) ∈ outerOptions R) :
    LastState d E U ((R.erase v).erase w) (link G (inr v) (inr w)) := by
  obtain ⟨hv,hw,hne⟩ := outer_iff.mp hp
  have ho := (hg.outer_option v w).mpr hp
  have he := mem_options.mp ho
  refine ⟨hg.valid.link ho,?_,?_,?_,?_⟩
  · intro a b hab
    simp [link,hg.inside a b hab]
  · intro a b
    simp [link,hg.separated]
  · intro a
    have ha := hg.deficit a
    by_cases h : a = v
    · subst a
      simpa [deg_link he.2.2.1 he.2.2.2,hv] using ha
    by_cases h' : a = w
    · subst a
      have hb := (mem_options.mp (flip_option hg.valid.simple ho)).2.2
      rw [link_comm]
      simpa [deg_link hb.1 hb.2,hw] using ha
    rw [deg_link_other G (by simp [h]) (by simp [h'])]
    simpa [h,h'] using ha
  · intro a ha b hb
    simp only [mem_erase] at ha hb
    simp [link,ha.1,ha.2.1,hg.independent _ ha.2.2 _ hb.2.2]

lemma LastState.left_move (hg : LastState d E U R G) (he : Target d E) (hu : U ⊆ E)
    (hp : (x,y) ∈ U) :
    LastState d E (U.erase (x,y)) R (link G (inl x) (inl y)) := by
  have hxy : x < y := he.1 _ (hu hp)
  have ho := (hg.inner_option he hu hxy).mpr (he.inside hu hp)
  refine ⟨hg.valid.link ho,?_,?_,?_,?_⟩
  · intro a b hab
    have hne : ¬ (a = y ∧ b = x) := by omega
    simp only [link,inl.injEq,hg.inside _ _ hab,mem_sdiff,mem_erase,Prod.mk.injEq,ne_eq]
    by_cases h : a = x ∧ b = y
    · obtain ⟨rfl,rfl⟩ := h
      simp [hu hp]
    simp [h,hne]
  · intro a b
    simp [link,hg.separated]
  · intro a
    rw [deg_link_other G (by simp) (by simp)]
    exact hg.deficit a
  · intro a ha b hb
    simp [link,hg.independent _ ha _ hb]

lemma LastState.endgame (hg : LastState d E ∅ ∅ G) (he : Target d E) :
    realizes d E G := by
  refine ⟨?_,hg.separated,?_⟩
  · intro z
    cases z with
    | inl x => simpa [star] using hg.inner_deficit he (empty_subset _) x
    | inr v => simpa using hg.deficit v
  · intro x y hxy
    simpa using hg.inside x y hxy

lemma run_impossible {V : Type} [Fintype V] (d : ℕ) (E : Graph V → Prop)
    (x y : V) (he : ∀ G, E G → ¬ G x y) (t : ℕ) {G : Graph V} (h : G x y) :
    run d (indicator E) t G = 0 := by
  induction t generalizing G with
  | zero => simp [run,indicator,show ¬ E G from fun h' => he G h' h]
  | succ t ih =>
    rw [run]
    split
    · have hz (p : V × V) : run d (indicator E) t (link G p.1 p.2) = 0 := ih (Or.inl h)
      simp [hz]
    exact ih h

lemma mixed_zero (E : EdgeSet k) (d t : ℕ) (G : Graph (Fin k ⊕ Fin m))
    (x : Fin k) (v : Fin m) :
    run d (indicator (realizes d E)) t (link G (inl x) (inr v)) = 0 :=
  run_impossible d _ (inl x) (inr v) (fun _ h => h.2.1 _ _) t
    (Or.inr (Or.inl ⟨rfl,rfl⟩))

lemma forbidden_zero (d t : ℕ) (G : Graph (Fin k ⊕ Fin m))
    (hp : (x,y) ∈ insidePairs E U) (hn : (x,y) ∉ U) :
    run d (indicator (realizes d E)) t (link G (inl x) (inl y)) = 0 := by
  obtain ⟨_,hlt,hne⟩ := mem_filter.mp hp
  apply run_impossible d _ (inl x) (inl y) _ t (Or.inr (Or.inl ⟨rfl,rfl⟩))
  intro H he h
  exact hne (mem_sdiff.mpr ⟨(he.2.2 _ _ hlt).mp h,hn⟩)

end LateClique
