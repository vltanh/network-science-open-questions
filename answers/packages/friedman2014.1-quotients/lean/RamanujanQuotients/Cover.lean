module

public import RamanujanQuotients.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RamanujanQuotients

/-- Each representative has a unique lift on each side. See `lem:pair`. -/
theorem pair {G I : Type} [Group G] (D : Fold G I) :
    (∀ x, decode D (project D x) (D.side x) = x) ∧
    (∀ x b, project D (decode D x b) = x ∧ D.side (decode D x b) = b) := by
  constructor
  · intro x
    cases e : D.side x <;> simp [project, decode, e, ← mul_assoc, D.hh]
  · intro x b
    cases b <;> simp [decode, project, D.swap, x.2, ← mul_assoc, D.hh]

/-- Labels commute with projection onto the representatives. See `lem:edge`. -/
theorem edge {G I : Type} [Group G] (D : Fold G I) (x : Part D) (i : I) :
    (step D x i).1 = D.h * (x.1 * D.s i) ∧
    ∀ b, decode D x b * D.s i = decode D (step D x i) (!b) := by
  have e : (step D x i).1 = D.h * (x.1 * D.s i) := by
    simp [step, project, D.cross, x.2]
  refine ⟨e, ?_⟩
  intro b
  cases b <;> simp [decode, e, ← mul_assoc, D.hh]

/-- Distinct neighbors, no loops and reverse labels descend. See `thm:simple`. -/
theorem simple {G I : Type} [Group G] (D : Fold G I)
    (hd : Function.Injective D.s)
    (ht : ∀ x i, x * D.s i ≠ D.h * x)
    (rev : I → I) (hr : ∀ i, D.s i * D.s (rev i) = 1) (x : Part D) :
    Function.Injective (step D x) ∧ (∀ i, step D x i ≠ x) ∧
    ∀ i, step D (step D x i) (rev i) = x := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j e
    have u := congrArg Subtype.val e
    rw [(edge D x i).1, (edge D x j).1] at u
    exact hd (mul_left_cancel (mul_left_cancel u))
  · intro i e
    have u := congrArg Subtype.val e
    rw [(edge D x i).1] at u
    apply ht x.1 i
    simpa [← mul_assoc, D.hh] using congrArg (D.h * ·) u
  · intro i
    apply Subtype.ext
    rw [(edge D (step D x i) _).1, (edge D x i).1]
    simp [mul_assoc, hr, ← mul_assoc D.h D.h, D.hh]

/-- A word lifts to the corresponding group product. See `lem:endpoint`. -/
theorem endpoint {G I : Type} [Group G] (D : Fold G I) (x : G) (w : List I) :
    walk D (project D x) w = project D (x * value D w) := by
  induction w generalizing x with
  | nil => simp [walk, value]
  | cons i w ih =>
    have u : step D (project D x) i = project D (x * D.s i) := by
      have e := (edge D (project D x) i).2 (D.side x)
      rw [(pair D).1] at e
      rw [e, ((pair D).2 _ _).1]
    change walk D (step D (project D x) i) w = _
    rw [u, ih]
    simp [value, mul_assoc]

/-- Connectivity upstairs gives connectedness and nonbipartiteness downstairs. See `thm:connected`. -/
theorem connected {G I : Type} [Group G] (D : Fold G I) (hc : spans D) :
    (∀ x y : Part D, ∃ w : List I, walk D x w = y) ∧
    ¬ ∃ f : Part D → Bool, ∀ x i, f (step D x i) = !(f x) := by
  constructor
  · intro x y
    obtain ⟨w,hw⟩ := hc (decode D x false) (decode D y false)
    refine ⟨w,?_⟩
    have e := endpoint D (decode D x false) w
    rw [hw, ((pair D).2 _ _).1, ((pair D).2 _ _).1] at e
    exact e
  · rintro ⟨f,hf⟩
    have e (x : G) (w : List I) :
        f (project D (x * value D w)) = D.side (x * value D w) ↔
        f (project D x) = D.side x := by
      induction w generalizing x with
      | nil => simp [value]
      | cons i w ih =>
        have ee : project D (x * D.s i) = step D (project D x) i := by
          simpa [walk, value] using (endpoint D x [i]).symm
        rw [show x * value D (i :: w) = (x * D.s i) * value D w by
          simp [value, mul_assoc], ih, ee, hf, D.cross]
        simp
    let x := project D 1
    obtain ⟨w,hw⟩ := hc (decode D x true) (decode D x false)
    have u := e (decode D x true) w
    rw [hw, ((pair D).2 _ _).1, ((pair D).2 _ _).2, ((pair D).2 _ _).1,
      ((pair D).2 _ _).2] at u
    cases h : f x <;> simp [h] at u

/-- The part sizes and sums are exact. See `lem:sheet`. -/
theorem sheet {G I : Type} [Group G] [Fintype G] (D : Fold G I) :
    Fintype.card G = 2 * Fintype.card (Part D) ∧
    ∀ (b : Bool) (f : Part D → ℝ),
      (∑ x : G, if D.side x = b then f (project D x) else 0) = ∑ x, f x := by
  let e : G ≃ Part D × Bool :=
    { toFun := fun x => (project D x, D.side x)
      invFun := fun y => decode D y.1 y.2
      left_inv := (pair D).1
      right_inv := fun y => Prod.ext ((pair D).2 _ _).1 ((pair D).2 _ _).2 }
  constructor
  · rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
  · intro b f
    rw [Fintype.sum_equiv e (fun x => if D.side x = b then f (project D x) else 0)
      (fun y => if y.2 = b then f y.1 else 0) (fun _ => rfl),
      Fintype.sum_prod_type]
    cases b <;> simp

/-- A relative spectral bound descends to every centered eigenmode. See `thm:transfer`. -/
theorem transfer {G I : Type} [Group G] [Fintype G] [Fintype I]
    (D : Fold G I) (R : ℝ) (hb : relative D R)
    (f : Part D → ℝ) (z : ℝ) (hf : f ≠ 0) (hz : ∑ x, f x = 0)
    (he : mode (step D) f z) : |z| ≤ R := by
  apply hb (fun x => f (project D x)) z
  · intro h
    apply hf
    funext x
    have u : f (project D (decode D x false)) = 0 := congrFun h _
    rw [((pair D).2 _ _).1] at u
    exact u
  · intro b
    exact ((sheet D).2 b f).trans hz
  · intro x
    refine Eq.trans ?_ (he (project D x))
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg f (show project D (x * D.s i) = step D (project D x) i by
      simpa [walk, value] using (endpoint D x [i]).symm)

end RamanujanQuotients
