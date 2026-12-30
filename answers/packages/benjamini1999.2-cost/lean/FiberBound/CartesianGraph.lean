module

public import FiberBound.General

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

/-- A step in the Cartesian product changes a single coordinate. -/
def adj (R : V → V → Prop) (U : W → W → Prop) (u v : V × W) :=
  (R u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ U u.2 v.2)

def generators (S : Finset G) (T : Finset H) :=
  (S ×ˢ ({1} : Finset H)) ∪ (({1} : Finset G) ×ˢ T)

lemma disjoint (h : 1 ∉ S) (T : Finset H) :
    Disjoint (S ×ˢ ({1} : Finset H)) (({1} : Finset G) ×ˢ T) := by
  rw [disjoint_left]
  intro p hp hp'
  exact h ((mem_singleton.mp (mem_product.mp hp').1) ▸ (mem_product.mp hp).1)

lemma card_generators (h : 1 ∉ S) (T : Finset H) :
    (generators S T).card = S.card + T.card := by
  rw [generators,card_union_of_disjoint (disjoint h T)]
  simp

lemma model (he : cayley R e S) (hf : cayley U f T) :
    cayley (adj R U) (e.prodCongr f) (generators S T) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [generators,mem_union,mem_product,mem_product]
    exact fun h => h.elim (fun h => he.1 h.1) (fun h => hf.1 h.2)
  · rintro ⟨g,h⟩ ht
    simp only [generators,mem_union,mem_product,mem_singleton,Prod.fst_inv,Prod.snd_inv,
      inv_eq_one] at ht ⊢
    rcases ht with ⟨hg,rfl⟩|⟨rfl,hh⟩
    · exact Or.inl ⟨he.2.1 _ hg,rfl⟩
    · exact Or.inr ⟨rfl,hf.2.1 _ hh⟩
  · let D := Subgroup.closure (generators S T : Set (G × H))
    have hl : Subgroup.closure (S : Set G) ≤ D.comap (MonoidHom.inl G H) := by
      refine (Subgroup.closure_le _).mpr fun g hg => Subgroup.subset_closure ?_
      exact mem_union_left _ (mem_product.mpr ⟨hg,mem_singleton_self _⟩)
    have hr : Subgroup.closure (T : Set H) ≤ D.comap (MonoidHom.inr G H) := by
      refine (Subgroup.closure_le _).mpr fun h hh => Subgroup.subset_closure ?_
      exact mem_union_right _ (mem_product.mpr ⟨mem_singleton_self _,hh⟩)
    rw [he.2.2.1] at hl
    rw [hf.2.2.1] at hr
    apply D.eq_top_iff'.mpr
    rintro ⟨g,h⟩
    have ha : (g,(1:H)) ∈ D := hl (Subgroup.mem_top g)
    have hb : ((1:G),h) ∈ D := hr (Subgroup.mem_top h)
    simpa using D.mul_mem ha hb
  · rintro ⟨g,h⟩ ⟨g',h'⟩
    simp [adj,generators,he.2.2.2,hf.2.2.2,inv_mul_eq_one,eq_comm,and_comm]

/-- Coordinates of a finite set at a fixed value of the other projection. -/
def sectionAt {Z : Type} (K : Finset Z) (p : Z → V) (q : Z → W) (w : W) :=
  (K.filter fun z => q z = w).image p

def row (K : Finset (V × W)) := sectionAt K Prod.fst Prod.snd

def col (K : Finset (V × W)) := sectionAt K Prod.snd Prod.fst

@[simp] lemma mem_row {K : Finset (V × W)} {v : V} {w : W} :
    v ∈ row K w ↔ (v,w) ∈ K := by simp [row,sectionAt,Prod.exists]

@[simp] lemma mem_col {K : Finset (V × W)} {v : V} {w : W} :
    w ∈ col K v ↔ (v,w) ∈ K := by simp [col,sectionAt,Prod.exists]

/-- The degree inside any finite set splits into the degrees in the two slices. -/
lemma degree (he : cayley R e S) (hf : cayley U f T) (K : Finset (V × W)) (v : V) (w : W) :
    induced (adj R U) K (v,w) = induced R (row K w) v + induced U (col K v) w := by
  obtain ⟨g,rfl⟩ := e.surjective v
  obtain ⟨h,rfl⟩ := f.surjective w
  change induced (adj R U) K (e.prodCongr f (g,h)) = _
  rw [(model he hf).degree,generators,sum_union (disjoint he.1 _),sum_product,sum_product,
    he.degree,hf.degree]
  simp only [sum_singleton,Equiv.prodCongr_apply,Prod.map_apply,
    Prod.mk_mul_mk,mul_one,mem_row,mem_col]

lemma degree_rect (he : cayley R e S) (hf : cayley U f T) {K : Finset V} {L : Finset W}
    {v : V} {w : W} (hv : v ∈ K) (hw : w ∈ L) :
    induced (adj R U) (K ×ˢ L) (v,w) = induced R K v + induced U L w := by
  have h₁ : row (K ×ˢ L) w = K := by ext; simp [hw]
  have h₂ : col (K ×ˢ L) v = L := by ext; simp [hv]
  rw [degree he hf,h₁,h₂]

end Cartesian
end FiberBound
