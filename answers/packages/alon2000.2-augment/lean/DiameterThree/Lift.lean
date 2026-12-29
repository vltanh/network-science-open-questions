module

public import DiameterThree.Core

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

variable {V : Type} [Fintype V]

private lemma cost (o : V) (B : Finset V) (H : SimpleGraph V)
    (h : ∀ x y, H.Adj x y → (x = o ∧ y ∈ B) ∨ (y = o ∧ x ∈ B)) :
    #H.edgeFinset ≤ B.card := by
  have sub : H.edgeFinset ⊆ B.image (fun x => s(o,x)) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have a : H.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      rcases h x y a with ⟨rfl,hb⟩ | ⟨rfl,hb⟩
      · exact mem_image.mpr ⟨y,hb,rfl⟩
      · exact mem_image.mpr ⟨x,hb,Sym2.eq_swap⟩
  exact (card_le_card sub).trans card_image_le

omit [Fintype V] in
private lemma back {G : SimpleGraph V} {x y : V} (h : Step G x y) : Step G y x := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr h.symm

omit [Fintype V] in
private lemma cover {W : Type} (R : SimpleGraph W) (G : SimpleGraph V) (h : Three G)
    (i : V → W) (o : W)
    (mapped : ∀ x y, Step G x y → Step R (i x) (i y))
    (dich : ∀ x, (∃ u, x = i u) ∨ Step R x o)
    (near : ∀ x, ∃ y, Step R (i x) (i y) ∧ Step R (i y) o) : Three R := by
  intro x y
  rcases dich x with ⟨u,rfl⟩ | a <;> rcases dich y with ⟨v,rfl⟩ | b
  · obtain ⟨w,z,e,f,g⟩ := h u v
    exact ⟨i w,i z,mapped _ _ e,mapped _ _ f,mapped _ _ g⟩
  · obtain ⟨w,e,f⟩ := near u
    exact ⟨i w,o,e,f,back b⟩
  · obtain ⟨w,e,f⟩ := near v
    exact ⟨o,i w,a,back f,back e⟩
  · exact ⟨o,o,a,Or.inl rfl,back b⟩

private lemma boundMap {W : Type} [Fintype W] (G : SimpleGraph V) (i : V ↪ W)
    (K : SimpleGraph W) (D : ℕ) (hd : Bounded G D)
    (eq : ∀ x y, K.Adj x y ↔ ∃ u v, G.Adj u v ∧ i u = x ∧ i v = y) :
    Bounded K D := by
  intro x
  by_cases pos : 0 < K.degree x
  · obtain ⟨y,hy⟩ := (K.degree_pos_iff_exists_adj x).mp pos
    obtain ⟨u,v,_,rfl,_⟩ := (eq x y).mp hy
    have sub : K.neighborFinset (i u) ⊆ (G.neighborFinset u).image i := by
      intro z hz
      obtain ⟨u',v',e,a,b⟩ := (eq _ _).mp ((K.mem_neighborFinset _ _).mp hz)
      have he := i.injective a
      subst u'
      exact mem_image.mpr ⟨v',(G.mem_neighborFinset _ _).mpr e,b⟩
    exact (card_le_card sub).trans (card_image_le.trans (hd u))
  · omega

/-- Attach a new centre to a dominating set and to arbitrary additional vertices. See `lem:lift`. -/
theorem lift (V : Type) [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hd : Bounded G D) (hr : Three G) (A : Finset V) (ha : Dominates G A) (k : ℕ) :
    Witness (Fintype.card V + k + 1) D (A.card + k) := by
  let W := V ⊕ Option (Fin k)
  let i : V ↪ W := Function.Embedding.inl
  let j : Fin k → W := fun v => Sum.inr (some v)
  let o : W := Sum.inr none
  let B := (A.image i) ∪ (univ.image j)
  let K := SimpleGraph.map i G
  let H := SimpleGraph.fromRel (fun x y => x = o ∧ y ∈ B)
  have avoid (x : V) : i x ≠ o := by change Sum.inl x ≠ Sum.inr none; exact Sum.inl_ne_inr
  have spec (x y) (e : H.Adj x y) : (x = o ∧ y ∈ B) ∨ (y = o ∧ x ∈ B) :=
    ((SimpleGraph.fromRel_adj _ _ _).mp e).2
  have atO (x : W) (hx : x ∈ B) : Step (K ⊔ H) x o := by
    by_cases he : x = o
    · exact Or.inl he
    exact Or.inr ((SimpleGraph.sup_adj _ _ _ _).mpr (Or.inr
      ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨he, Or.inr ⟨rfl,hx⟩⟩)))
  refine ⟨W, inferInstance, K, H, ?_, ?_, ?_, ?_, ?_⟩
  · simp [W, Nat.add_assoc]
  · exact boundMap G i K D hd (fun x y => SimpleGraph.map_adj i G x y)
  · intro x y h e
    obtain ⟨u,v,_,rfl,rfl⟩ := (SimpleGraph.map_adj i G _ _).mp e
    rcases spec _ _ h with a | a
    · exact avoid u a.1
    · exact avoid v a.1
  · exact (cost o B H spec).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le (card_image_le.trans (by simp))))
  · have mapped : ∀ x y, Step G x y → Step (K ⊔ H) (i x) (i y) := by
      rintro x y (rfl|a)
      · exact Or.inl rfl
      · exact Or.inr ((SimpleGraph.sup_adj _ _ _ _).mpr
          (Or.inl ((SimpleGraph.map_adj i G _ _).mpr ⟨x,y,a,rfl,rfl⟩)))
    apply cover _ G hr i o mapped
    · rintro (x|(_|x))
      · exact Or.inl ⟨x,rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (atO (j x) (mem_union_right _ (mem_image_of_mem _ (mem_univ x))))
    · intro x
      obtain ⟨y,hy,a⟩ := ha x
      exact ⟨y,mapped _ _ a,atO _ (mem_union_left _ (mem_image_of_mem _ hy))⟩

end DiameterThree
