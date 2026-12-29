module

public import ShoreMatch.Encode

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ShoreMatch

variable {V I C E A : Type}

private def shared [Fintype A] (g f : A → A) :=
  univ.filter fun x => g x = f x ∧ g x ≠ x

private lemma reroute [Fintype A] {L : A → A → Prop} {g f : A → A}
    (hg : Matching L g) (hf : Matching L f) {u v : A}
    (hu : f u = u) (hv : g u = v) (hne : v ≠ u) :
    ∃ j, Matching L j ∧ #(Exposed j) ≤ #(Exposed f) ∧ #(shared g f) < #(shared g j) := by
  let w := f v
  have fw : f w = v := hf.1 v
  have gv : g v = u := by rw [← hv,hg.1 _]
  have n : w ≠ u := fun e => hne (by rw [← fw,e,hu])
  let j (x : A) := if x = u then v else if x = v then u else if x = w then w else f x
  have ju : j u = v := by simp [j]
  have jv : j v = u := by simp [j,hne]
  have jw (h : w ≠ v) : j w = w := by simp [j,n,h]
  have js (x) (a : x ≠ u) (b : x ≠ v) (c : x ≠ w) : j x = f x := by simp [j,a,b,c]
  refine ⟨j,⟨?_,?_⟩,?_,card_lt_card ?_⟩
  · intro x
    by_cases a : x = u
    · rw [a,ju,jv]
    by_cases b : x = v
    · rw [b,jv,ju]
    by_cases c : x = w
    · subst x
      rw [jw b,jw b]
    have p : f x ≠ u := fun h => a (hf.1.injective (h.trans hu.symm))
    have q : f x ≠ v := fun h => c (hf.1.injective (h.trans fw.symm))
    have z : f x ≠ w := fun h => b (hf.1.injective h)
    rw [js x a b c,js _ p q z,hf.1 _]
  · intro x
    by_cases a : x = u
    · rw [a,ju,← hv]
      exact hg.2 u
    by_cases b : x = v
    · rw [b,jv,← gv]
      exact hg.2 v
    by_cases c : x = w
    · subst x
      rw [jw b]
      exact fun h => (h rfl).elim
    rw [js x a b c]
    exact hf.2 x
  · have sub : Exposed j ⊆ insert w ((Exposed f).erase u) := by
      intro x hx
      have e := (exposed_iff _ _).mp hx
      by_cases c : x = w
      · exact mem_insert.mpr (.inl c)
      have a : x ≠ u := by
        rintro rfl
        exact hne (ju.symm.trans e)
      have b : x ≠ v := by
        rintro rfl
        exact hne (e.symm.trans jv)
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨a,(exposed_iff _ _).mpr
        ((js x a b c).symm.trans e)⟩))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (card_erase_add_one (s := Exposed f) ((exposed_iff _ _).mpr hu)).le)
  have sub : shared g f ⊆ shared g j := by
    intro x hx
    obtain ⟨e,h⟩ := (mem_filter.mp hx).2
    have a : x ≠ u := by
      rintro rfl
      exact h (e.trans hu)
    have b : x ≠ v := by
      rintro rfl
      exact n (e.symm.trans gv)
    have c : x ≠ w := by
      rintro rfl
      exact a (hg.1.injective (e.trans (fw.trans hv.symm)))
    exact mem_filter.mpr ⟨mem_univ _,e.trans (js x a b c).symm,h⟩
  exact (ssubset_iff_of_subset sub).mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hv.trans ju.symm,
    fun h => hne (hv.symm.trans h)⟩,fun h => (mem_filter.mp h).2.2
      ((mem_filter.mp h).2.1.trans hu)⟩

/-- Some maximum matching preserves every already covered vertex. See `lem:improve`. -/
theorem improve (A : Type) [Fintype A] (L : A → A → Prop)
    (g : A → A) (hg : Matching L g) :
    ∃ f, Matching L f ∧ Exposed f ⊆ Exposed g ∧
      ∀ h, Matching L h → #(Exposed f) ≤ #(Exposed h) := by
  let S := univ.filter (Matching L)
  obtain ⟨p,hp,mp⟩ := S.exists_min_image (fun f => #(Exposed f))
    ⟨g,mem_filter.mpr ⟨mem_univ _,hg⟩⟩
  let T := S.filter fun f => #(Exposed f) ≤ #(Exposed p)
  obtain ⟨f,hf,mf⟩ := T.exists_max_image (fun f => #(shared g f)) ⟨p,mem_filter.mpr ⟨hp,le_rfl⟩⟩
  obtain ⟨hs,b⟩ := mem_filter.mp hf
  have h := (mem_filter.mp hs).2
  refine ⟨f,h,?_,fun z hz => b.trans (mp z (mem_filter.mpr ⟨mem_univ _,hz⟩))⟩
  intro u hu
  apply (exposed_iff _ _).mpr
  by_contra n
  obtain ⟨j,hj,eq,gt⟩ := reroute hg h ((exposed_iff _ _).mp hu) rfl n
  exact (not_lt_of_ge (mf j (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,eq.trans b⟩))) gt

end ShoreMatch
