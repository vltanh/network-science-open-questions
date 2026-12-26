module

public import FixedEdges.Entries

/-! A placement assigns a block of consecutive slots to each component.
The vertices within each block are free to permute. -/

@[expose] public noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace FixedEdges

variable {I : Type} {k e : I → ℕ} {n : ℕ} {G : SimpleGraph (Fin n)}

abbrev Slots (k : I → ℕ) := (i : I) × Fin (k i)
abbrev Place (k : I → ℕ) (n : ℕ) := Slots k ≃ Fin n

def piece (G : SimpleGraph (Fin n)) (θ : Place k n) (i : I) : SimpleGraph (Fin (k i)) :=
  G.comap (fun x => θ ⟨i, x⟩)

def Split (G : SimpleGraph (Fin n)) (e : I → ℕ) (θ : Place k n) : Prop :=
  (∀ a b, G.Reachable (θ a) (θ b) ↔ a.1 = b.1) ∧
    ∀ i, (piece G θ i).edgeSet.ncard = e i

def Fits (f : I ≃ G.ConnectedComponent) (θ : Place k n) : Prop :=
  ∀ a, G.connectedComponentMk (θ a) = f a.1

variable {θ : Place k n} {f : I ≃ G.ConnectedComponent}

private def blockEquiv (h : Fits f θ) (i : I) : Fin (k i) ≃ (f i) :=
  Equiv.ofBijective
    (fun x => (⟨θ ⟨i, x⟩, ((f i).mem_supp_iff _).mpr (h ⟨i, x⟩)⟩ : f i))
    (by
      constructor
      · intro x y he
        have hx := θ.injective (congrArg Subtype.val he)
        simpa using hx
      · rintro ⟨v, hv⟩
        obtain ⟨⟨j, x⟩, rfl⟩ := θ.surjective v
        have hij : j = i := f.injective ((h ⟨j, x⟩).symm.trans (((f i).mem_supp_iff _).mp hv))
        subst j
        exact ⟨x, rfl⟩)

private def blockIso (h : Fits f θ) (i : I) : piece G θ i ≃g (f i).toSimpleGraph where
  toEquiv := blockEquiv h i
  map_rel_iff' := by intros; rfl

lemma fits_vertices (h : Fits f θ) (i : I) :
    (f i).supp.ncard = k i := by
  rw [(f i).ncard_supp, ← Nat.card_congr (blockEquiv h i), Nat.card_fin]

lemma fits_edges (h : Fits f θ) (i : I) :
    (f i).toSimpleGraph.edgeSet.ncard = (piece G θ i).edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (blockIso h i).mapEdgeSet).symm

lemma fits_split (p : Labels k e G) (h : Fits p.val θ) : Split G e θ := by
  constructor
  · intro a b
    rw [← ConnectedComponent.eq, h a, h b, p.val.injective.eq_iff]
  · intro i
    rw [← fits_edges h i]
    exact congrArg Prod.snd (p.property i)

lemma split_label (hk : ∀ i, 0 < k i) (h : Split G e θ) :
    ∃ p : Labels k e G, Fits p.val θ := by
  let root (i : I) : Slots k := ⟨i, ⟨0, hk i⟩⟩
  let g (i : I) := G.connectedComponentMk (θ (root i))
  have hg (a : Slots k) : G.connectedComponentMk (θ a) = g a.1 :=
    ConnectedComponent.sound ((h.1 _ _).mpr rfl)
  have hb : Function.Bijective g := by
    constructor
    · intro i j hij
      exact (h.1 (root i) (root j)).mp (ConnectedComponent.exact hij)
    · intro c
      obtain ⟨v, hv⟩ := c.nonempty_supp
      obtain ⟨a, rfl⟩ := θ.surjective v
      exact ⟨a.1, (hg a).symm.trans ((c.mem_supp_iff _).mp hv)⟩
  let f := Equiv.ofBijective g hb
  have ht : Fits f θ := hg
  refine ⟨⟨f, ?_⟩, ht⟩
  intro i
  exact Prod.ext (fits_vertices ht i) ((fits_edges ht i).trans (h.2 i))

lemma split_connected (hk : ∀ i, 0 < k i) (h : Split G e θ) (i : I) :
    (piece G θ i).Connected := by
  obtain ⟨p, hp⟩ := split_label hk h
  exact (blockIso hp i).connected_iff.mpr (p.val i).connected_toSimpleGraph

private def indexEquiv (k : I → ℕ) (i : I) :
    {x : Slots k // x.1 = i} ≃ Fin (k i) where
  toFun := fun ⟨⟨_, x⟩, h⟩ => h ▸ x
  invFun x := ⟨⟨i, x⟩, rfl⟩
  left_inv := by rintro ⟨⟨j, x⟩, h⟩; change j = i at h; subst j; rfl
  right_inv := by intro x; rfl

lemma placement_count [Fintype I] (p : Labels k e G) :
    Nat.card {θ : Place k n // Fits p.val θ} = ∏ i, Nat.factorial (k i) := by
  let l (x : Slots k) := x.1
  let r (v : Fin n) := p.val.symm (G.connectedComponentMk v)
  have hc (i : I) : Nat.card {x // l x = i} = k i := by
    rw [Nat.card_congr (indexEquiv k i), Nat.card_fin]
  have hd (i : I) : Nat.card {v // r v = i} = k i := by
    have eqv : {v // r v = i} ≃ (p.val i) := Equiv.subtypeEquiv (Equiv.refl _) (by
      intro v
      exact p.val.symm_apply_eq.trans ((p.val i).mem_supp_iff v).symm)
    rw [Nat.card_congr eqv, ← (p.val i).ncard_supp]
    exact congrArg Prod.fst (p.property i)
  have he : {θ : Place k n // Fits p.val θ} ≃ Preserves l r := Equiv.subtypeEquiv
    (Equiv.refl _) (fun _ => forall_congr' fun _ => p.val.symm_apply_eq.symm)
  rw [Nat.card_congr he, preserving_count l r (fun i => (hc i).trans (hd i).symm)]
  simp only [hc]

end FixedEdges
