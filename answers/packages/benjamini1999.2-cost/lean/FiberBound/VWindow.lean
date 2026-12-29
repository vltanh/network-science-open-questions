module

public import FiberBound.VTree
public import FiberBound.General

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

open Virtual.Tree Relation

variable {A H G : Type}

def spans (U : Finset (FreeGroup A)) (x : FreeGroup A) : Prop :=
  ReflTransGen (fun u v : FreeGroup A => v ∈ U ∧ ∃ d : Dir A, v = u * letter d) 1 x

lemma spans.mono {U V : Finset (FreeGroup A)} {x : FreeGroup A}
    (h : spans U x) (h' : U ⊆ V) : spans V x :=
  ReflTransGen.mono (r := fun u v : FreeGroup A => v ∈ U ∧ ∃ d : Dir A, v = u * letter d)
    (p := fun u v : FreeGroup A => v ∈ V ∧ ∃ d : Dir A, v = u * letter d)
    (fun _ _ he => ⟨h' he.1,he.2⟩) 1 x h

lemma span_path (x : FreeGroup A) :
    ∃ U : Finset (FreeGroup A), x ∈ U ∧ ∀ y ∈ U, spans U y := by
  suffices ∀ l : List (Dir A), ∃ U, FreeGroup.mk l ∈ U ∧ ∀ y ∈ U, spans U y by
    simpa only [FreeGroup.mk_toWord] using this x.toWord
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨{1},mem_singleton_self _,fun y hy => ?_⟩
    rw [mem_singleton.mp hy]
    exact ReflTransGen.refl
  | append_singleton l d ih =>
    obtain ⟨U,hu,h⟩ := ih
    let x := FreeGroup.mk (l ++ [d])
    refine ⟨insert x U,mem_insert_self _ _,fun y hy => ?_⟩
    rcases mem_insert.mp hy with rfl | hy
    · exact ReflTransGen.tail (spans.mono (h _ hu) (subset_insert _ _))
        ⟨mem_insert_self _ _,d,FreeGroup.mul_mk.symm⟩
    · exact (h y hy).mono (subset_insert _ _)

lemma span_cover (T : Finset (FreeGroup A)) :
    ∃ B : Window A, T ⊆ B.val ∧ ∀ y ∈ B.val, spans B.val y := by
  choose U hU hu using (span_path (A := A))
  let V := (insert (1:FreeGroup A) T).biUnion U
  have hv (x) (hx : x ∈ insert (1:FreeGroup A) T) : x ∈ V :=
    mem_biUnion.mpr ⟨x,hx,hU _⟩
  refine ⟨⟨V,hv _ (mem_insert_self _ _)⟩,fun x hx => hv _ (mem_insert_of_mem hx),?_⟩
  intro y hy
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy
  exact (hu x y h).mono (fun z hz => mem_biUnion.mpr ⟨x,hx,hz⟩)

/-- Companion Lemma 5 `lem:windowExists`.
A connected finite window covers the edge table. -/
theorem windowExists {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) : ∃ B : Window A, covers R B := by
  let T := ((univ : Finset H) ×ˢ S).image fun v => (e (e.symm (1,v.1) * v.2)).1
  obtain ⟨B,ht,hB⟩ := span_cover T
  refine ⟨B,?_,hB⟩
  intro h v hv
  apply ht
  let g := e.symm (1,h)
  let x := e.symm v
  have h' : g⁻¹ * x ∈ S := (he.1.2.2.2 g x).mp (by simpa [g,x])
  exact mem_image.mpr ⟨(h,g⁻¹*x),mem_product.mpr ⟨mem_univ _,h'⟩,by simp [g,x]⟩

variable [Group G] {R : Site A H → Site A H → Prop} {e : G ≃ Site A H} {S : Finset G}

lemma treeChart.shift_iff (he : treeChart R e S) (x : FreeGroup A) (v w : Site A H) :
    R (shift x v) (shift x w) ↔ R v w := by
  obtain ⟨g,hg⟩ := he.2 x
  rw [← hg]
  exact he.1.move_iff g _ _

lemma site_inj {B : Window A} : Function.Injective (@site A H B) := by
  rintro ⟨⟨x,h⟩,j⟩ ⟨⟨y,h'⟩,k⟩ e
  simpa [site] using e

@[simp] lemma shift_id (v : Site A H) : shift 1 v = v := Prod.ext (mul_one _) rfl

@[simp] lemma move_center (x : FreeGroup A) (h : H) :
    shift x (1,h) = (x,h) := Prod.ext (one_mul _) rfl

end Virtual

end FiberBound
