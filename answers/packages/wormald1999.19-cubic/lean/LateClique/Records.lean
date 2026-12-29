module

public import LateClique.OutsideGeometry

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {s k n K d t : ℕ} {G : Graph (Fin n)}
  {S T : Finset (Fin n)} {P : EdgeSet k} {F : EdgeSet K}
  {m r : Fin s → ℕ} {E : ∀ i, EdgeSet (m i)} {e : Pieces m r ≃ Fin K}

def recorded (f : Fin k ↪ Fin n) (G : Graph (Fin n)) :=
  (fullSet k).filter fun p => G (f p.1) (f p.2)

lemma recorded_inside (hs : Simple G) (f : Fin k ↪ Fin n) (x y : Fin k) :
    G (f x) (f y) ↔ adjacency (recorded f G) x y := by
  have hh : G (f y) (f x) ↔ G (f x) (f y) := ⟨hs.2 _ _,hs.2 _ _⟩
  rcases lt_trichotomy x y with h|h|h
  · simp [adjacency,recorded,fullSet,h,h.not_gt]
  · subst y
    simp [adjacency,recorded,fullSet,hs.1]
  simp [adjacency,recorded,fullSet,h,h.not_gt,hh]

lemma occurrence.separated {f : Fin k ↪ Fin n} (h : occurrence P f G) :
    LateClique.separated G (sites f) := by
  intro x hx y hy he
  obtain ⟨x,rfl⟩ := (sites_mem _ _).mp hx
  exact hy ((sites_mem _ _).mpr (h.2 x y he))

lemma recorded_occurs (hs : Simple G) {f : Fin k ↪ Fin n} (h : separated G (sites f)) :
    occurrence (recorded f G) f G := by
  refine ⟨recorded_inside hs f,?_⟩
  intro x y he
  apply (sites_mem _ _).mp
  by_contra hn
  exact h _ (sites_val f x) _ hn he

lemma recorded_unique (hf : Target d P) {f : Fin k ↪ Fin n} (h : occurrence P f G) :
    recorded f G = P := by
  ext ⟨x,y⟩
  simp only [recorded,mem_filter,fullSet,mem_univ,true_and]
  constructor
  · exact fun ⟨hxy,he⟩ => (adjacency_forward hf hxy).mp ((h.1 x y).mp he)
  intro hp
  exact ⟨hf.1 _ hp,(h.1 x y).mpr (Or.inl hp)⟩

def neighborSlot (x : Fin k) (p : Fin k × Fin k) :=
  if x = p.1 then p.2 else p.1

lemma star_form {x : Fin k} {p : Fin k × Fin k} (h : p ∈ star P x)
    (hp : ∀ p ∈ P, p.1 < p.2) :
    p = (min x (neighborSlot x p), max x (neighborSlot x p)) := by
  obtain ⟨he,hx⟩ := mem_filter.mp h
  have hh := hp _ he
  rcases hx with h|h
  · rw [neighborSlot,ite_eq_left h,h,min_eq_left hh.le,max_eq_right hh.le]
  rw [neighborSlot,ite_eq_right (by omega),h,min_eq_right hh.le,max_eq_left hh.le]

lemma recorded_target (hs : Simple G) (hr : regular d G)
    {f : Fin k ↪ Fin n} (h : separated G (sites f)) : Target d (recorded f G) := by
  have hp (p) (hh : p ∈ recorded f G) : p.1 < p.2 :=
    (mem_filter.mp (mem_filter.mp hh).1).2
  refine ⟨hp,?_⟩
  intro x
  rw [← hr (f x),deg]
  apply card_bij (fun p _ => f (neighborSlot x p))
  · intro p hh
    obtain ⟨he,hx⟩ := mem_filter.mp hh
    have hxy := (mem_filter.mp he).2
    apply mem_neighbors.mpr
    unfold neighborSlot
    split
    · rename_i h'
      rw [h']
      exact hxy
    rw [hx.resolve_left (by assumption)]
    exact hs.2 _ _ hxy
  · intro p h₁ q h₂ he
    have h' := f.injective he
    exact (star_form h₁ hp).trans (by rw [h']; exact (star_form h₂ hp).symm)
  intro y hy
  have ha := recorded_occurs hs h
  obtain ⟨y,rfl⟩ := ha.2 x y (mem_neighbors.mp hy)
  rcases (ha.1 x y).mp (mem_neighbors.mp hy) with he|he
  · exact ⟨(x,y),mem_filter.mpr ⟨he,Or.inl rfl⟩,by simp [neighborSlot]⟩
  have hh : x ≠ y := (hp _ he).ne.symm
  exact ⟨(y,x),mem_filter.mpr ⟨he,Or.inr rfl⟩,by simp [neighborSlot,hh]⟩

lemma recorded_sum (hs : Simple G) (hr : regular d G) (f : Fin k ↪ Fin n) :
    (∑ F ∈ shapes d k, if occurrence F f G then (1:ℕ) else 0) =
      if separated G (sites f) then 1 else 0 := by
  split
  · rename_i h
    rw [sum_eq_single (recorded f G)]
    · exact ite_eq_left (recorded_occurs hs h)
    · intro Q hq hne
      exact ite_eq_right fun hh => hne (recorded_unique (mem_filter.mp hq).2 hh).symm
    exact fun hn => (hn (mem_filter.mpr ⟨mem_univ _,recorded_target hs hr h⟩)).elim
  rename_i h
  exact sum_eq_zero fun _ _ => ite_eq_right fun hh => h hh.separated

def onSet (e : Fin k ≃ ↥S) : Fin k ↪ Fin n :=
  e.toEmbedding.trans (Function.Embedding.subtype (fun x => x ∈ S))

lemma sites_eq (e : Fin k ≃ ↥S) : sites (onSet e) = S := by
  ext v
  rw [sites_mem]
  constructor
  · rintro ⟨x,rfl⟩
    exact (e x).property
  intro hv
  exact ⟨e.symm ⟨v,hv⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

lemma onSet_onto {f : Fin k ↪ Fin n} (h : sites f = S) :
    ∃ e : Fin k ≃ ↥S, onSet e = f := by
  subst S
  exact ⟨siteLabels f,rfl⟩

lemma sites_fibre (h : #S = k) :
    #(univ.filter (fun f : Fin k ↪ Fin n => sites f = S)) = k.factorial := by
  have he : Fintype.card (Fin k) = Fintype.card ↥S := by simp [h]
  have hf := Fintype.card_equiv (Fintype.equivOfCardEq he)
  rw [Fintype.card_fin] at hf
  rw [← hf,← card_univ]
  symm
  apply card_bij (fun e _ => onSet e)
  · exact fun e _ => mem_filter.mpr ⟨mem_univ _,sites_eq e⟩
  · intro e _ e' _ h'
    apply Equiv.ext
    intro x
    exact Subtype.ext (congrArg (fun f => f x) h')
  intro f hf
  obtain ⟨e,he⟩ := onSet_onto (mem_filter.mp hf).2
  exact ⟨e,mem_univ _,he⟩

lemma records_count (hs : Simple G) (hr : regular d G) (k : ℕ) :
    ∑ F ∈ shapes d k, Fintype.card (Occurrences F G) =
      #(cutSets k G) * k.factorial := by
  simp only [Occurrences,Fintype.card_subtype,card_filter]
  rw [sum_comm]
  simp only [recorded_sum hs hr,← card_filter]
  have he (f : Fin k ↪ Fin n) : sites f ∈ cutSets k G ↔ separated G (sites f) := by
    simp [sites]
  simp_rw [← he]
  rw [← sum_card_fiberwise_eq_card_filter,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun S hS => sites_fibre (cutSets_mem.mp hS).1

end LateClique
