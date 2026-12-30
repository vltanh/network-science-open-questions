module

public import GlobalFlow.Route

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace GlobalFlow

variable {V : Type}

private lemma leaf (R : V → V → Prop) (c : V → V → ℤ) (b : V → ℤ)
    (U : Finset V) (M : ℤ) (pos : ∀ x y, 0 ≤ c x y) (ok : good R c b U M)
    (free : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬R x y) (size : U.card ≤ 2) :
    ∃ f, routes R c b U M f := by
  have m := ok.2 U ⟨Subset.refl _,fun _ _ _ y _ => y⟩
  have mp := m.1.trans m.2
  have bal := ok.1
  obtain h | h | h : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
  · have eq := card_eq_zero.mp h
    subst U
    exact ⟨fun _ _ => 0,by simp [routes]⟩
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    simp only [sum_singleton] at bal
    refine ⟨fun _ _ => 0, ?_⟩
    simp [routes,bal]
    split <;> [exact mp; exact pos _ _]
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp h
  have upper (a d : V) (ad : a ≠ d) (pair : ({x,y} : Finset V) = {a,d}) :
      max (b a) 0 ≤ c a d := by
    have cl : closed R {x,y} {a} := by
      have mem : a ∈ ({x,y} : Finset V) := by rw [pair]; simp
      refine ⟨singleton_subset_iff.mpr mem,?_⟩
      intro i hi j hj ij
      obtain rfl := mem_singleton.mp hi
      exact mem_singleton.mpr (by_contra fun ji => free _ mem _ hj (Ne.symm ji) ij)
    have fit := (ok.2 _ cl).1
    rw [pair] at fit
    have e : ({a,d} : Finset V) \ {a} = {d} := by ext; simp; grind
    simp only [slack,e,cross,sum_singleton] at fit
    exact max_le (by omega) (pos _ _)
  refine ⟨fun a d => if a = d then 0 else max (b a) 0,?_,?_⟩
  · intro a ha d hd
    by_cases ad : a = d
    · simp [ad]
      split <;> [exact mp; exact pos _ _]
    have pair : ({x,y} : Finset V) = {a,d} := by
      simp at ha hd
      ext
      simp
      grind
    simpa [ad,free a ha d hd ad] using upper a d ad pair
  · intro a ha
    simp [ne] at bal
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [ne,ne.symm] <;> omega

/-- `thm:route`. Closed cut slacks in the prescribed range give an integral routing of bounded transfers. -/
theorem construct (R : V → V → Prop)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (anti : ∀ x y, R x y → R y x → x = y)
    (c : V → V → ℤ) (pos : ∀ x y, 0 ≤ c x y)
    (wide : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬R x y) → A.card ≤ 2)
    (U : Finset V) (b : V → ℤ) (M : ℤ) (ok : good R c b U M) :
    ∃ f, routes R c b U M f := by
  induction U using Finset.strongInductionOn generalizing b with
  | _ U ih =>
    by_cases free : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬R x y
    · exact leaf R c b U M pos ok free (wide _ free)
    push Not at free
    obtain ⟨v,hv,u,hu,ne,vu⟩ := free
    let T := U.powerset.filter fun X => closed R U X ∧ u ∈ X ∧ v ∉ X
    have mem (X : Finset V) : X ∈ T ↔ closed R U X ∧ u ∈ X ∧ v ∉ X := by
      simp only [T, mem_filter, mem_powerset]
      exact ⟨fun z => z.2,fun z => ⟨z.1.1,z⟩⟩
    have ex : T.Nonempty := by
      refine ⟨U.filter (fun x => x = u ∨ R u x), (mem _).mpr ⟨?_,?_,?_⟩⟩
      · refine ⟨filter_subset _ _,?_⟩
        intro x hx y hy xy
        apply mem_filter.mpr
        refine ⟨hy,Or.inr ?_⟩
        rcases (mem_filter.mp hx).2 with rfl | ux
        · exact xy
        exact trans _ _ _ ux xy
      · simp [hu]
      · intro h
        exact (mem_filter.mp h).2.elim ne fun uv => ne (anti _ _ vu uv)
    obtain ⟨A,ha,small⟩ := exists_min_image T (slack c b U) ex
    obtain ⟨cl,ua,va⟩ := (mem _).mp ha
    have opt : pivot R c b U A u v :=
      ⟨cl,ua,mem_sdiff.mpr ⟨hv,va⟩,vu, fun X e p q => small _ ((mem X).mpr ⟨e,p,q⟩)⟩
    obtain ⟨a,g⟩ := split R c b U A u v M ok opt
    obtain ⟨f,lf⟩ := ih A ((ssubset_iff_of_subset cl.1).mpr ⟨v,hv,va⟩) _ a
    have proper : U \ A ⊂ U :=
      (ssubset_iff_of_subset sdiff_subset).mpr ⟨u,hu,fun z => (mem_sdiff.mp z).2 ua⟩
    obtain ⟨w,rg⟩ := ih _ proper _ g
    exact ⟨_,combine R c b U A u v M f w pos ok opt lf rg⟩

end GlobalFlow
