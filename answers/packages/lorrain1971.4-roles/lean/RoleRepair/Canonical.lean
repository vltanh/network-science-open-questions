module

public import RoleRepair.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RoleRepair


variable {V M : Type}

/-- A surjective incidence and operation projection descends the category laws. See `lem:category`. -/
theorem category {V M A B : Type} {X : Table V M} {Y : Table A B}
    {f : V → A} {g : M → B} (h : Projects X Y f g) (l : Laws X) : Laws Y := by
  constructor
  · intro m
    obtain ⟨a,rfl⟩ := h.labels m
    obtain ⟨x,y,e⟩ := l.occurs a
    exact ⟨f x, f y, by rwa [← h.link]⟩
  · intro m n
    obtain ⟨a,rfl⟩ := h.labels m
    obtain ⟨b,rfl⟩ := h.labels n
    rw [← h.comp, Ne, Option.map_eq_none_iff, ← Ne, l.definedAt]
    constructor
    · rintro ⟨x,y,z,r,s⟩
      exact ⟨f x, f y, f z, by rwa [← h.link], by rwa [← h.link]⟩
    · rintro ⟨x,y,z,r,s⟩
      obtain ⟨x,rfl⟩ := h.actors x
      obtain ⟨y,rfl⟩ := h.actors y
      obtain ⟨z,rfl⟩ := h.actors z
      exact ⟨x,y,z,by rwa [h.link], by rwa [h.link]⟩
  · intro m n p x y z o r s
    obtain ⟨a,rfl⟩ := h.labels m
    obtain ⟨b,rfl⟩ := h.labels n
    obtain ⟨x,rfl⟩ := h.actors x
    obtain ⟨y,rfl⟩ := h.actors y
    obtain ⟨z,rfl⟩ := h.actors z
    rw [← h.comp] at o
    cases q : X.op (a,b) with
    | none => simp [q] at o
    | some c =>
      simp [q] at o
      subst p
      rw [← h.link]
      exact l.chain a b c x y z q (by rwa [h.link]) (by rwa [h.link])
  · intro m n p x y z u r s t
    obtain ⟨a,rfl⟩ := h.labels m
    obtain ⟨b,rfl⟩ := h.labels n
    obtain ⟨c,rfl⟩ := h.labels p
    obtain ⟨x,rfl⟩ := h.actors x
    obtain ⟨y,rfl⟩ := h.actors y
    obtain ⟨z,rfl⟩ := h.actors z
    obtain ⟨u,rfl⟩ := h.actors u
    have d := congrArg (Option.map g)
      (l.assoc a b c x y z u (by rwa [h.link]) (by rwa [h.link]) (by rwa [h.link]))
    rw [← h.comp, ← h.comp b c]
    cases e : X.op (a,b) <;> cases j : X.op (b,c) <;> simp [e,j,h.comp] at d ⊢ <;> exact d

/-- A compatible pair induces a category on any chosen class names. See `thm:quotient`. -/
theorem quotient {V M A B : Type} {X : Table V M} {f : V → A} {g : M → B}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : Compatible X (fun x y => f x = f y) (fun m n => g m = g n)) (l : Laws X) :
    ∃ Y, Projects X Y f g ∧ Laws Y := by
  let a : A → V := fun x => (hf x).choose
  let b : B → M := fun x => (hg x).choose
  have u (x : V) : f x = f (a (f x)) := (hf (f x)).choose_spec.symm
  have v (m : M) : g m = g (b (g m)) := (hg (g m)).choose_spec.symm
  let Y : Table A B :=
    ⟨fun i => X.tie (b i.1,a i.2.1,a i.2.2), fun i => (X.op (b i.1,b i.2)).map g⟩
  have q : Projects X Y f g := by
    refine ⟨hf,hg,fun m x y => h.link (v m) (u x) (u y),?_⟩
    intro m n
    change (X.op (m,n)).map g = (X.op (b (g m), b (g n))).map g
    have p := h.comp (v m) (v n)
    cases i : X.op (m,n) <;> cases j : X.op (b (g m), b (g n)) <;>
      simp [i,j,lift] at p ⊢
    exact p
  exact ⟨Y,q,category q l⟩

lemma liftEq {R : M → M → Prop} (h : Equivalence R) : Equivalence (lift R) := by
  constructor
  · rintro (_|x)
    · trivial
    exact h.refl x
  · rintro (_|x) (_|y) e <;> simp only [lift] at *
    exact h.symm e
  · rintro (_|x) (_|y) (_|z) e f <;> simp only [lift] at *
    exact h.trans e f

lemma liftMono {R S : M → M → Prop} (h : finer R S) : finer (lift R) (lift S) := by
  rintro (_|x) (_|y) e <;> simp only [lift] at *
  exact h e

lemma stageEq (X : Table V M) (k : ℕ) : Equivalence (stage X k) := by
  induction k with
  | zero =>
    simp only [stage]
    exact ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h g i => (h i).trans (g i)⟩
  | succ k ih =>
    have e := liftEq ih
    simp only [stage]
    exact ⟨fun x => ⟨ih.refl x, fun _ _ => e.refl _⟩,
      fun h => ⟨ih.symm h.1, fun d i => e.symm (h.2 d i)⟩,
      fun h g => ⟨ih.trans h.1 g.1, fun d i => e.trans (h.2 d i) (g.2 d i)⟩⟩

lemma stable (X : Table V M) {x y : M} (h : roles X x y) (d : Bool) (i : M) :
    lift (roles X) (X.op (slot d x i)) (X.op (slot d y i)) := by
  have q (k : ℕ) : lift (stage X k) (X.op (slot d x i)) (X.op (slot d y i)) := by
    have p := h (k+1)
    rw [stage] at p
    exact p.2 d i
  revert q
  cases X.op (slot d x i) <;> cases X.op (slot d y i) <;> simp [lift,roles]

/-- The row and column test and iterated multiplication refinement give the coarsest compatible pair. See `thm:canonical`. -/
theorem canonical {V M : Type} (X : Table V M) :
    Compatible X (people X) (roles X) ∧
      ∀ P R, Compatible X P R → finer P (people X) ∧ finer R (roles X) := by
  have r : Equivalence (roles X) := ⟨fun m k => (stageEq X k).refl m,
    fun h k => (stageEq X k).symm (h k), fun h g k => (stageEq X k).trans (h k) (g k)⟩
  constructor
  · refine ⟨⟨fun _ _ _ => rfl, fun h d i => (h d i).symm,
      fun h g d i => (h d i).trans (g d i)⟩, r, ?_, ?_⟩
    · intro m n x y u v a b c
      have l := a 0
      rw [stage] at l
      exact (l (x,u)).trans ((b true (n,u)).trans (c false (n,y)))
    · intro m n i j a b
      exact (liftEq r).trans (stable X a true i) (stable X b false n)
  · intro P R h
    constructor
    · rintro x y a (_|_) ⟨m,i⟩
      · exact h.link (h.role.refl m) (h.actor.refl i) a
      · exact h.link (h.role.refl m) a (h.actor.refl i)
    · intro m n a k
      induction k generalizing m n with
      | zero =>
        rw [stage]
        exact fun i => h.link a (h.actor.refl _) (h.actor.refl _)
      | succ k ih =>
        rw [stage]
        refine ⟨ih a,?_⟩
        intro d i
        apply liftMono (R := R) (fun _ _ c => ih c)
        cases d
        · exact h.comp (h.role.refl _) a
        exact h.comp a (h.role.refl _)

end RoleRepair
