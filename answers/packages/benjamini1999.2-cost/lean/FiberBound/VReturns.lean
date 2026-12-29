module

public import FiberBound.VUpper

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Patch

open Virtual.Tree

lemma sum_sup {I : Type} (D : Finset I) (X : I → Set ℝ)
    (hn : ∀ i, (X i).Nonempty) {c : ℝ}
    (h : ∀ f : I → ℝ, (∀ i, f i ∈ X i) → (∑ i ∈ D, f i) ≤ c) :
    (∑ i ∈ D, sSup (X i)) ≤ c := by
  induction D using Finset.induction_on generalizing c with
  | empty =>
    choose f hf using hn
    simpa using h f hf
  | insert i D hi ih =>
    rw [sum_insert hi,← le_sub_iff_add_le]
    apply csSup_le (hn i)
    intro a ha
    rw [sub_eq_add_neg,le_add_neg_iff_add_le,add_comm,← le_sub_iff_add_le]
    refine ih ?_
    intro f hf
    let g := Function.update f i a
    have hg (j) : g j ∈ X j := by
      by_cases he : j = i
      · simpa [he,g] using ha
      · simpa [g,he] using hf j
    have he : ∑ j ∈ D, g j = ∑ j ∈ D, f j :=
      sum_congr rfl fun j hj => Function.update_of_ne (show j ≠ i from
        fun h => hi (h ▸ hj)) _ _
    have hh := h g hg
    rw [sum_insert hi,he,show g i = a by simp [g]] at hh
    linarith

variable {A H : Type} [Fintype A] [Fintype H] {B : Window A}
  {R : Site A H → Site A H → Prop} {t : ℝ}

def returns (R : Site A H → Site A H → Prop) (t : ℝ) (d : Dir A) (s : Mask B H) : Set ℝ :=
  {z | ∃ f : Field B H, legal f ∧ f 1 = s ∧ z = cone R t d f}

omit [Fintype A] in
lemma returns_ne (R : Site A H → Site A H → Prop) (t : ℝ) (d : Dir A) (s : Mask B H) :
    (returns R t d s).Nonempty := by
  obtain ⟨f,hf,h⟩ := root_state s
  exact ⟨_,f,hf,h,rfl⟩

lemma returns_bdd (hall : ∀ f : Field B H, legal f → total R t f ≤ 0)
    (d : Dir A) (s : Mask B H) : BddAbove (returns R t d s) := by
  obtain ⟨f,hf,rfl⟩ := root_state s
  refine ⟨-ray R t d f,?_⟩
  rintro _ ⟨g,hg,hs,rfl⟩
  let F := fun i => if i = d then below i f else below i g
  have hF : legal (graft (f 1) F) := by
    apply graft_legal
    · intro i
      unfold F
      split
      · exact hf.below i
      · exact hg.below i
    · intro i
      unfold F
      split
      · exact hf.touch i
      · rw [← hs]
        exact hg.touch i
  have h₁ : ray R t d (graft (f 1) F) = ray R t d f := by
    rw [graft_ray,ray_below]
    simp [F]
  have h₂ : cone R t d (graft (f 1) F) = cone R t d g := by
    rw [cone_split _ _ hF,cone_split _ _ hg,graft_root,hs]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [graft_ray,ray_below]
    simp [F,(mem_erase.mp hi).1]
  have hh := hall _ hF
  rw [← fuse _ _ hF d,h₁,h₂] at hh
  linarith only [hh]


lemma realize_children (s : Mask B H) (D : Finset (Dir A)) (f : Dir A → Mask B H)
    (ha : ∀ i ∈ D, agree i s (f i))
    (z : Dir A → ℝ) (hz : ∀ i, z i ∈ returns R t (back i) (f i)) :
    ∃ g : Field B H, legal g ∧ g 1 = s ∧ ∀ i ∈ D, ray R t i g = z i := by
  choose g hg h₁ h₂ using hz
  obtain ⟨u,hu,rfl⟩ := root_state s
  let F := fun i => if i ∈ D then g i else below i u
  refine ⟨graft (u 1) F, ?_,graft_root _ _,?_⟩
  · apply graft_legal
    · intro i
      unfold F
      split
      · exact hg i
      · exact hu.below i
    · intro i
      unfold F
      split
      · rename_i hi
        rw [h₁]
        exact ha i hi
      · exact hu.touch i
  · intro i hi
    rw [graft_ray,h₂]
    simp [F,hi]

lemma potential_exists (hall : ∀ f : Field B H, legal f → total R t f ≤ 0) :
    t ∈ finiteProgram R B := by
  let U := fun d s => sSup (returns R t d (B := B) s)
  refine ⟨U,?_,?_,?_⟩
  · intro d
    apply le_csSup (returns_bdd hall _ _)
    refine ⟨fun _ _ => false,?_,rfl,?_⟩
    · refine ⟨by simp,fun _ _ _ _ _ => rfl⟩
    · simp [cone]
  · intro d s f ha
    rw [add_comm,← le_sub_iff_add_le]
    refine sum_sup _ (fun i => returns R t (back i) (f i))
      (fun i => returns_ne _ _ _ _) ?_
    intro z hz
    obtain ⟨g,hg,hs,hz'⟩ := realize_children s (univ.erase d) f
      (fun i hi => ha i (mem_erase.mp hi).1) z hz
    have hle : cone R t d g ≤ U d s :=
      le_csSup (returns_bdd hall _ _) ⟨g,hg,hs,rfl⟩
    rw [cone_split _ _ hg,hs,sum_congr rfl hz'] at hle
    linarith only [hle]
  · intro s f ha
    rw [add_comm,← le_sub_iff_add_le]
    refine sum_sup _ (fun i => returns R t (back i) (f i))
      (fun i => returns_ne _ _ _ _) ?_
    intro z hz
    obtain ⟨g,hg,hs,hz'⟩ := realize_children s univ f (fun i _ => ha i) z hz
    have hh := hall _ hg
    rw [total_split _ _ hg,hs,sum_congr rfl hz'] at hh
    linarith only [hh]

end Patch

end Virtual

end FiberBound
