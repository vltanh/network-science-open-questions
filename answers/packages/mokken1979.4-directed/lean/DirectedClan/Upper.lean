module

public import DirectedClan.Walk

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DirectedClan

variable {V : Type}

variable {G : V → V → Prop} {S : Set V} {m n a D : ℕ}

private theorem cut (h : Profile G S m n a D) (hd : a < D) :
    ∃ f, Trace G f a ∧ f 0 ∈ S ∧ f a ∈ S ∧ ∃ i ≤ a, f i ∉ S := by
  by_contra hn
  apply (Nat.not_le_of_gt hd)
  apply h.2.2.2.2
  intro x hx y hy
  obtain ⟨f,hf,rfl,rfl⟩ := (h.2.1 x hx y hy).trace
  exact hf.whole fun i hi => Classical.byContradiction fun h' =>
    hn ⟨f,hf,hx,hy,i,hi,h'⟩

private theorem threshold (h : Profile G S m n a D) (hd : a < D) :
    2*n < 3*a := by
  by_contra hn
  obtain ⟨f,hf,hx,hy,i,hi,ho⟩ := cut h hd
  have force (j k l : ℕ) (h₁ : j ≤ k) (h₂ : k ≤ l) (h₃ : l ≤ a)
      (hj : f j ∈ S) (hl : f l ∈ S) (ht : l-j+a ≤ n) : f k ∈ S := by
    let U := {v | v ∈ S ∨ v = f k}
    have hh : Ambient G U n := by
      rintro x (hx'|rfl) y (hy'|rfl)
      · exact h.1.2.2.2.1 x hx' y hy'
      · exact ((h.2.1 x hx' _ hj).trans
          (hf.segment (fun _ _ => Set.mem_univ _) h₁ (by omega))).pad (by omega)
      · exact ((hf.segment (fun _ _ => Set.mem_univ _) h₂ h₃).trans
          (h.2.1 _ hl y hy')).pad (by omega)
      exact stay (Set.mem_univ _) _ _
    exact h.1.2.2.2.2.2.1 U (fun _ hv => Or.inl hv) hh (Or.inr rfl)
  have mid : f (a/2) ∈ S := by
    let U := {v | v ∈ S ∨ v = f (a/2)}
    have hh : Ambient G U n := by
      rintro x (hx'|rfl) y (hy'|rfl)
      · exact h.1.2.2.2.1 x hx' y hy'
      · exact ((h.2.1 x hx' _ hx).trans
          (hf.segment (fun _ _ => Set.mem_univ _) (Nat.zero_le (a/2)) (by omega))).pad (by omega)
      · exact ((hf.segment (fun _ _ => Set.mem_univ _)
          (show a/2 ≤ a by omega) le_rfl).trans (h.2.1 _ hy y hy')).pad (by omega)
      exact stay (Set.mem_univ _) _ _
    exact h.1.2.2.2.2.2.1 U (fun _ hv => Or.inl hv) hh (Or.inr rfl)
  apply ho
  by_cases h' : i ≤ a/2
  · exact force 0 i (a/2) (by omega) h' (by omega) hx mid (by omega)
  exact force (a/2) i a (by omega) hi le_rfl mid hy (by omega)

private theorem onePath (h : Profile G S m n a D) (hd : a < D) :
    m+2 ≤ D+a := by
  by_contra hm
  obtain ⟨f,hf,hx,hy,i,hi,ho⟩ := cut h hd
  have hdm := h.2.2.2.2 m h.1.2.2.2.2.1
  let U := {v | v ∈ S ∨ ∃ i ≤ a, f i = v}
  have hs : S ⊆ U := fun _ hv => Or.inl hv
  have hu : ∀ j ≤ a, f j ∈ U := fun j hj => Or.inr ⟨j,hj,rfl⟩
  have old (x) (hx : x ∈ S) (y) (hy : y ∈ S) :=
    (h.2.2.1 x hx y hy).liftSet hs
  have hh : Inside G U m := by
    rintro x (h₁|⟨j,hj,rfl⟩) y (h₂|⟨k,hk,rfl⟩)
    · exact (old _ h₁ _ h₂).pad (by omega)
    · by_cases he : k = a
      · subst k; exact (old _ h₁ _ hy).pad (by omega)
      exact ((old _ h₁ _ hx).trans (hf.segment hu (Nat.zero_le _) hk)).pad (by omega)
    · by_cases he : j = 0
      · subst j; exact (old _ hx _ h₂).pad (by omega)
      exact ((hf.segment hu hj le_rfl).trans (old _ hy _ h₂)).pad (by omega)
    · by_cases he : j ≤ k
      · exact (hf.segment hu he hk).pad (by omega)
      exact (((hf.segment hu hj le_rfl).trans (old _ hy _ hx)).trans
        (hf.segment hu (Nat.zero_le _) hk)).pad (by omega)
  exact ho (h.1.2.2.2.2.2.2 U hs hh (hu i hi))

private theorem allPaths (h : Profile G S m n a D) (hd : a < D) :
    m+3 ≤ 3*a := by
  by_contra hm
  obtain ⟨f,hf,hx,hy,i,hi,ho⟩ := cut h hd
  have ha : 0 < a := by
    by_contra h'
    have : i = 0 := by omega
    exact ho (this.symm ▸ hx)
  let U := {v | v ∈ S ∨ ∃ g, Trace G g a ∧ g 0 ∈ S ∧ g a ∈ S ∧ ∃ j ≤ a, g j = v}
  have hs : S ⊆ U := fun _ hv => Or.inl hv
  have path (g) (hg : Trace G g a) (u : g 0 ∈ S) (v : g a ∈ S) :
      ∀ j ≤ a, g j ∈ U := fun j hj => Or.inr ⟨g,hg,u,v,j,hj,rfl⟩
  have old (x) (hx : x ∈ S) (y) (hy : y ∈ S) : Near G U x y a := by
    obtain ⟨g,hg,rfl,rfl⟩ := (h.2.1 x hx y hy).trace
    exact hg.whole (path g hg hx hy)
  have links (x) (hx : x ∈ U) :
      (∃ y ∈ S, Near G U x y (a-1)) ∧ (∃ y ∈ S, Near G U y x (a-1)) := by
    have base (z) (hz : z ∈ S) :
        (∃ y ∈ S, Near G U z y (a-1)) ∧ (∃ y ∈ S, Near G U y z (a-1)) :=
      ⟨⟨z,hz,stay (hs hz) _ _⟩,⟨z,hz,stay (hs hz) _ _⟩⟩
    rcases hx with hv|⟨g,hg,u,v,j,hj,rfl⟩
    · exact base _ hv
    by_cases h₀ : j = 0
    · subst j; exact base _ u
    by_cases h₁ : j = a
    · subst j; exact base _ v
    exact ⟨⟨_,v,(hg.segment (path g hg u v) hj le_rfl).pad (by omega)⟩,
      ⟨_,u,(hg.segment (path g hg u v) (Nat.zero_le _) hj).pad (by omega)⟩⟩
  have hh : Inside G U m := by
    intro x hu y hv
    obtain ⟨w,hw,p⟩ := (links x hu).1
    obtain ⟨z,hz,q⟩ := (links y hv).2
    exact ((p.trans (old w hw z hz)).trans q).pad (by omega)
  exact ho (h.1.2.2.2.2.2.2 U hs hh (path f hf hx hy i hi))

/-- The midpoint, one path and the union of short paths constrain the profile. See `thm:ceiling`. -/
theorem ceiling {V : Type} {G : V → V → Prop} {S : Set V} {m n a D : ℕ}
    (h : Profile G S m n a D) : Admissible m n a D := by
  have h0 := h
  obtain ⟨⟨hn,hm,_,han,hdm,_,_⟩,_,hD,amin,dmin⟩ := h
  refine ⟨hn,hm,amin n han,dmin m hdm,amin D ?_,fun h' => ?_⟩
  · exact fun x hx y hy => (hD x hx y hy).liftSet (Set.subset_univ S)
  have t := threshold h0 h'
  have v := onePath h0 h'
  have := dmin m hdm
  exact ⟨by omega,t,v,allPaths h0 h'⟩

end DirectedClan
