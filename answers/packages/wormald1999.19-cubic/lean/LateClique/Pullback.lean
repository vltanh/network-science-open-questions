module

public import LateClique.Stopped
public import LateClique.ComponentDefs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V U : Type} [Fintype V] [Fintype U] {d k n m j i : ℕ}
    {S T : Finset V} {G : Graph V} {f g : Graph V → ℝ}

def pull (e : V ≃ U) (G : Graph U) : Graph V := fun x y => G (e x) (e y)

omit [Fintype V] [Fintype U] in
lemma pull_link (e : V ≃ U) (G : Graph U) (x y : V) :
    pull e (link G (e x) (e y)) = link (pull e G) x y := by
  funext u v
  simp [pull,link]

lemma pull_deg (e : V ≃ U) (G : Graph U) (x : V) : deg (pull e G) x = deg G (e x) := by
  have h : (neighbors (pull e G) x).map e.toEmbedding = neighbors G (e x) := by
    ext y
    rw [mem_map_equiv,mem_neighbors,mem_neighbors,pull,Equiv.apply_symm_apply]
  rw [deg,deg,← h,card_map]

lemma pull_options (e : V ≃ U) (G : Graph U) (d : ℕ) :
    (options d univ (pull e G)).map (e.prodCongr e).toEmbedding = options d univ G := by
  ext ⟨x,y⟩
  rw [mem_map_equiv]
  simp [pull_deg,e.symm.injective.eq_iff,pull]

lemma pull_run (e : V ≃ U) (G : Graph U) (d t : ℕ) (g : Graph U → ℝ)
    (h : ∀ J, f (pull e J) = g J) :
    run d f t (pull e G) = run d g t G := by
  induction t generalizing G with
  | zero => exact h _
  | succ t ih =>
    rw [run,run,← pull_options e G d,card_map,sum_map]
    simp only [map_nonempty]
    split
    · congr 1
      apply sum_congr rfl
      rintro ⟨x,y⟩ _
      rw [← pull_link,ih]
      rfl
    exact ih G

lemma pull_process (e : V ≃ U) (d : ℕ) {E : Graph V → Prop} {F : Graph U → Prop}
    (h : ∀ J, E (pull e J) ↔ F J) :
    process d E = process d F := by
  rw [process,process,Fintype.card_congr e]
  exact pull_run e emptyGraph d _ _ (fun J => by simp [indicator,h])

lemma split_labels (S : Finset V) (hs : #S = k) (hm : Fintype.card V - k = m) :
    ∃ e : Fin k ⊕ Fin m ≃ V, ∀ x, x ∈ leftSide k m ↔ e x ∈ S := by
  let e₁ : Fin k ≃ ↥S := Fintype.equivOfCardEq (by simp [hs])
  let e₂ : Fin m ≃ {v : V // v ∉ S} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_coe,hs,hm])
  refine ⟨(e₁.sumCongr e₂).trans (Equiv.sumCompl (fun v => v ∈ S)),?_⟩
  rintro (x|y)
  · simp [leftSide]
  simp [leftSide,(e₂ y).property]

omit [Fintype V] [Fintype U] in
lemma pull_separated (e : V ≃ U) {T : Finset U} (h : ∀ x, x ∈ S ↔ e x ∈ T)
    (G : Graph U) : separated (pull e G) S ↔ separated G T := by
  apply e.forall_congr
  intro x
  rw [h]
  apply forall_congr'
  intro _
  apply e.forall_congr
  intro y
  simp only [pull,h]

lemma pull_small (e : V ≃ U) {T : Finset U} (h : ∀ x, x ∈ S ↔ e x ∈ T)
    (d : ℕ) (G : Graph U) : smallFinish d S (pull e G) ↔ smallFinish d T G := by
  rw [smallFinish,smallFinish,pull_separated e h]
  refine and_congr_right fun _ => and_congr (e.forall_congr ?_) (e.forall_congr ?_)
  · intro x
    rw [h]
    apply forall_congr'
    intro _
    exact e.forall_congr fun y => by simp [pull,h]
  intro x
  simp only [pull_deg,h]

lemma small_symmetric (S : Finset (Fin n)) (hs : #S = k) (d : ℕ) :
    process d (smallFinish d S) = process d (smallFinish d (leftSide k (n-k))) := by
  obtain ⟨e,h⟩ := split_labels S hs (show Fintype.card (Fin n)-k = n-k by simp)
  exact (pull_process e d (pull_small e h _)).symm

lemma cut_symmetric (S : Finset (Fin n)) (hs : #S = k) (d : ℕ) :
    process d (fun G => separated G S) =
      process d (fun G => separated G (leftSide k (n-k))) := by
  obtain ⟨e,h⟩ := split_labels S hs (show Fintype.card (Fin n)-k = n-k by simp)
  exact (pull_process e d (pull_separated e h)).symm

end LateClique
