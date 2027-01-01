module

public import CliqueSubdivisions.AttachVertex
public import CliqueSubdivisions.CyclicBase

@[expose] public section

namespace CliqueSubdivisions.Contact

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Cyclic Simplicity

variable {n : ℕ} {S T : EdgeSet n} {C : Finset (Fin n)} {x y u v : Fin n}

/-- A transposition acting on edges inside C alone. -/
def swapEdge (C : Finset (Fin n)) (x y : Fin n) (e : Label n) : Label n :=
  if ends e ⊆ C then
    (edgeLabels n).symm
      ⟨(ends e).image (Equiv.swap x y),mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_image_of_injective _ (Equiv.swap x y).injective]
        exact (mem_powersetCard.mp (edgeLabels n e).property).2⟩⟩
  else e

def rotate (C : Finset (Fin n)) (x y : Fin n) (T : EdgeSet n) := T.image (swapEdge C x y)

lemma swap_stays (hx : x ∈ C) (hy : y ∈ C) (hu : u ∈ C) : Equiv.swap x y u ∈ C := by
  rw [Equiv.swap_apply_def]
  split
  · exact hy
  split
  · exact hx
  exact hu

lemma ends_swap {e : Label n} (he : ends e ⊆ C) (x y : Fin n) :
    ends (swapEdge C x y e) = (ends e).image (Equiv.swap x y) := by
  rw [swapEdge,ite_eq_left he]
  exact congrArg Subtype.val ((edgeLabels n).apply_symm_apply _)

lemma swap_inside {e : Label n} (he : ends e ⊆ C) (hx : x ∈ C) (hy : y ∈ C) :
    ends (swapEdge C x y e) ⊆ C := by
  rw [ends_swap he]
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact swap_stays hx hy (he hj)

lemma swap_back (hx : x ∈ C) (hy : y ∈ C) : Function.Involutive (swapEdge C x y) := by
  intro e
  by_cases h : ends e ⊆ C
  · apply (edgeLabels n).injective
    apply Subtype.ext
    change ends (swapEdge C x y (swapEdge C x y e)) = ends e
    rw [ends_swap (swap_inside h hx hy),ends_swap h,image_image]
    simp only [Function.comp_def,Equiv.swap_apply_self,image_id']
  simp [swapEdge,h]

lemma rotate_back (hx : x ∈ C) (hy : y ∈ C) :
    Function.Involutive (rotate C x y) := by
  intro U
  unfold rotate
  rw [image_image]
  simp only [Function.comp_def,swap_back hx hy _,image_id']

lemma outside_rotate (hx : x ∈ C) (hy : y ∈ C) (T : EdgeSet n) :
    outside C (rotate C x y T) = outside C T := by
  ext e
  rw [outside,outside,mem_filter,mem_filter]
  constructor
  · rintro ⟨he,hn⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have h : ¬ ends i ⊆ C := fun hs => hn (swap_inside hs hx hy)
    rw [swapEdge,ite_eq_right h]
    exact ⟨hi,h⟩
  rintro ⟨he,hn⟩
  exact ⟨mem_image.mpr ⟨e,he,ite_eq_right hn⟩,hn⟩

lemma rotate_adj (C : Finset (Fin n)) (x y : Fin n) (hu : u ∈ C) (hv : v ∈ C)
    (ha : (host T).Adj u v) :
    (host (rotate C x y T)).Adj (Equiv.swap x y u) (Equiv.swap x y v) := by
  obtain ⟨hne,e,he,he'⟩ := ha
  have hin : ends e ⊆ C := by
    change ends e = {u,v} at he'
    rw [he']
    exact insert_subset hu (singleton_subset_iff.mpr hv)
  refine ⟨(Equiv.swap x y).injective.ne hne,swapEdge C x y e,mem_image_of_mem _ he,?_⟩
  change ends e = {u,v} at he'
  change ends (swapEdge C x y e) = _
  rw [ends_swap hin,he',image_insert,image_singleton]

lemma rotate_nbr_le (hx : x ∈ C) (hy : y ∈ C) (hu : u ∈ C) (T : EdgeSet n) :
    (nbr (host T) C u).card ≤
      (nbr (host (rotate C x y T)) C (Equiv.swap x y u)).card := by
  rw [← card_image_of_injective _ (Equiv.swap x y).injective]
  apply card_le_card
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨swap_stays hx hy hi,rotate_adj C x y hu hi he⟩

lemma rotate_nbr (hx : x ∈ C) (hy : y ∈ C) (hu : u ∈ C) (T : EdgeSet n) :
    (nbr (host T) C u).card =
      (nbr (host (rotate C x y T)) C (Equiv.swap x y u)).card := by
  refine le_antisymm (rotate_nbr_le hx hy hu T) ?_
  have h := rotate_nbr_le hx hy (swap_stays hx hy hu) (rotate C x y T)
  rwa [rotate_back hx hy _,Equiv.swap_apply_self] at h

lemma rotate_core (hx : x ∈ verts T) (hy : y ∈ verts T) :
    verts (rotate (verts T) x y T) = verts T := by
  apply core_replacement (host T)
  · intro i hi
    have ht := swap_stays hx hy hi
    have hm := (core_thick (host T) _ ht).trans (rotate_nbr_le hx hy ht T)
    rwa [Equiv.swap_apply_self] at hm
  intro u hu v he
  obtain ⟨hne,e,he,h⟩ := he
  have hn : ¬ ends e ⊆ verts T := fun hg => hu (hg (by unfold ends;rw [h];simp))
  have ho : e ∈ outside (verts T) (rotate (verts T) x y T) := mem_filter.mpr ⟨he,hn⟩
  rw [outside_rotate hx hy] at ho
  exact ⟨hne,e,(mem_filter.mp ho).1,h⟩

lemma rotate_mem (hx : x ∈ verts T) (hy : y ∈ verts T) :
    rotate (verts T) x y T ∈ bucket T := by
  have h := split_size (rotate (verts T) x y T)
  have hu : (rotate (verts T) x y T).card = T.card :=
    card_image_of_injective _ (swap_back hx hy).injective
  rw [rotate_core hx hy,outside_rotate hx hy,hu] at h
  have hs : size (rotate (verts T) x y T) = size T :=
    Nat.add_right_cancel (h.trans (split_size T).symm)
  rw [bucket_mem,key,key,rotate_core hx hy,outside_rotate hx hy,hs]

lemma same_verts (hT : T ∈ bucket S) : verts T = verts S :=
  congrArg Prod.fst ((bucket_mem _ _).mp hT)

lemma rotate_bucket (hx : x ∈ verts S) (hy : y ∈ verts S) (hT : T ∈ bucket S) :
    rotate (verts S) x y T ∈ bucket S := by
  have he := same_verts hT
  rw [← he] at hx hy
  rw [← bucket_eq hT,← he]
  exact rotate_mem hx hy

def excessAt (S : EdgeSet n) (x : Fin n) := (nbr (host S) (verts S) x).card - 2

lemma rotate_excess (hx : x ∈ verts S) (hy : y ∈ verts S) (hT : T ∈ bucket S) :
    excessAt T x = excessAt (rotate (verts S) x y T) y := by
  unfold excessAt
  rw [same_verts hT,same_verts (rotate_bucket hx hy hT),rotate_nbr hx hy hx,Equiv.swap_apply_left]

lemma swap_sum (hx : x ∈ verts S) (hy : y ∈ verts S) :
    ∑ T ∈ bucket S, excessAt T x = ∑ T ∈ bucket S, excessAt T y := by
  apply sum_bij' (fun T _ => rotate (verts S) x y T) (fun T _ => rotate (verts S) x y T)
  · exact fun _ hT => rotate_bucket hx hy hT
  · exact fun _ hT => rotate_bucket hx hy hT
  · exact fun T _ => rotate_back hx hy T
  · exact fun T _ => rotate_back hx hy T
  · exact fun _ hT => rotate_excess hx hy hT

end

end CliqueSubdivisions.Contact
