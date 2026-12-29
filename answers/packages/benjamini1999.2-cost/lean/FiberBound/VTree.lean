module

public import FiberBound.VDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Tree

variable {A H : Type}

@[simp] lemma twice (d : Dir A) : back (back d) = d := by
  simp [back]

@[simp] lemma inv_letter (d : Dir A) : (letter d)⁻¹ = letter (back d) := by
  simp [letter, FreeGroup.inv_mk, FreeGroup.invRev, back]

@[simp] lemma back_left (d : Dir A) : letter (back d) * letter d = 1 := by
  rw [← inv_letter, inv_mul_cancel]

@[simp] lemma back_right (d : Dir A) : letter d * letter (back d) = 1 := by
  rw [← inv_letter,mul_inv_cancel]

@[simp] lemma word_letter (d : Dir A) : (letter d).toWord = [d] := by
  simp [letter,FreeGroup.toWord_mk,FreeGroup.reduce.cons]

lemma countable [Fintype A] : Countable (FreeGroup A) :=
  (show Function.Injective (@FreeGroup.toWord A _) from
    fun _ _ h => FreeGroup.toWord_inj.mp h).countable

def depth (x : FreeGroup A) := x.toWord.length

/-- The first step out of the identity in the tree with left generator edges. -/
def route (x : FreeGroup A) : Option (Dir A) := x.toWord.getLast?

@[simp] lemma root : route (1 : FreeGroup A) = none := by
  simp [route]

@[simp] lemma direct (d : Dir A) : route (letter d) = some d := by
  simp [route]

lemma route_none {x : FreeGroup A} : route x = none ↔ x = 1 := by
  simp [route]

lemma via_inv (x : FreeGroup A) :
    (x⁻¹).toWord.head? = (route x).map back := by
  simp [FreeGroup.toWord_inv,FreeGroup.invRev,route]
  rfl

lemma depth_inv (x : FreeGroup A) : depth x⁻¹ = depth x := by
  simp [depth,FreeGroup.toWord_inv,FreeGroup.invRev]

lemma down (x : FreeGroup A) (d : Dir A)
    (h : x.toWord.head? ≠ some (back d)) :
    (letter d * x).toWord = d :: x.toWord := by
  rw [FreeGroup.toWord_mul,word_letter,List.singleton_append,FreeGroup.reduce.cons,
    FreeGroup.reduce_toWord]
  cases hx : x.toWord with
  | nil => rfl
  | cons e w =>
    have he : ¬(d.1 = e.1 ∧ d.2 = !e.2) := by
      intro hh
      have h' : e = back d := by
        ext
        · exact hh.1.symm
        · simp [back,hh.2]
      exact h (by rw [hx,h']; rfl)
    exact ite_eq_right he

lemma rising (x : FreeGroup A) (d : Dir A)
    (h : route x ≠ some (back d)) :
    route (x * letter d) = some d ∧ depth (x * letter d) = depth x + 1 := by
  have hn : (x⁻¹).toWord.head? ≠ some d := by
    rw [via_inv]
    cases e : route x with
    | none => simp
    | some j =>
      simp only [Option.map_some, ne_eq, Option.some.injEq]
      intro hj
      exact h (by rw [e,←hj,twice])
  have hw : ((x * letter d)⁻¹).toWord = back d :: (x⁻¹).toWord := by
    rw [mul_inv_rev,inv_letter,down]
    simpa only [twice] using hn
  constructor
  · have hh := via_inv (x * letter d)
    rw [hw,List.head?_cons] at hh
    cases e : route (x * letter d) with
    | none => simp [e] at hh
    | some j =>
      rw [e,Option.map_some,Option.some.injEq] at hh
      simpa using congrArg back hh.symm
  · rw [←depth_inv (x * letter d),←depth_inv x]
    simp only [depth,hw,List.length_cons]

lemma branch (x : FreeGroup A) (d : Dir A) :
    route (x * letter d) = some d ↔ route x ≠ some (back d) := by
  refine ⟨?_,fun h => (rising x d h).1⟩
  intro h hx
  have hi := via_inv x
  rw [hx,Option.map_some,twice] at hi
  have hu := via_inv (x * letter d)
  rw [h, Option.map_some] at hu
  have hword : ((x * letter d)⁻¹).toWord = (x⁻¹).toWord.tail := by
    rw [mul_inv_rev,inv_letter,FreeGroup.toWord_mul,word_letter,List.singleton_append,
      FreeGroup.reduce.cons,FreeGroup.reduce_toWord]
    cases he : (x⁻¹).toWord with
    | nil => simp [he] at hi
    | cons j w =>
      rw [he,List.head?_cons,Option.some.injEq] at hi
      subst j
      simp [back]
  rw [hword] at hu
  have hred := FreeGroup.isReduced_toWord (x := x⁻¹)
  cases he : (x⁻¹).toWord with
  | nil => simp [he] at hi
  | cons j w =>
    rw [he,List.head?_cons,Option.some.injEq] at hi
    subst j
    rw [he,List.tail_cons] at hu
    cases ew : w with
    | nil => simp [ew] at hu
    | cons k u =>
      rw [ew,List.head?_cons,Option.some.injEq] at hu
      subst k
      rw [he,ew] at hred
      simp [FreeGroup.IsReduced,back] at hred


lemma adjacent (x : FreeGroup A) (d : Dir A)
    (hx : x ≠ 1) (hy : letter d * x ≠ 1) :
    route (letter d * x) = route x := by
  have hne := mt (@route_none A x).mp hx
  have hne' := mt (@route_none A (letter d * x)).mp hy
  unfold route at *
  rw [FreeGroup.toWord_mul,word_letter,List.singleton_append,FreeGroup.reduce.cons,
    FreeGroup.reduce_toWord] at hne' ⊢
  cases he : x.toWord with
  | nil => exact (hne (by rw [he]; rfl)).elim
  | cons j w =>
    rw [he] at hne'
    by_cases h : d.1 = j.1 ∧ d.2 = !j.2
    · cases w with
      | nil => simp [h] at hne'
      | cons i t => simp [h]
    · simp [h]

lemma shift_mul (x y : FreeGroup A) (v : Site A H) :
    shift y (shift x v) = shift (x*y) v := by
  change (v.1*x*y,v.2) = (v.1*(x*y),v.2)
  rw [mul_assoc]

lemma unshift (x : FreeGroup A) (v : Site A H) :
    shift x⁻¹ (shift x v) = v := by
  rw [shift_mul,mul_inv_cancel]
  exact Prod.ext (mul_one _) rfl

lemma undo {B : Window A} (i : Dir A) {u v : Slot B H}
    (h : overlap i u v) : overlap (back i) v u := by
  unfold overlap at h ⊢
  rw [h,← inv_letter,unshift]

lemma symmetric {B : Window A} {i : Dir A} {s t : Mask B H}
    (h : agree i s t) : agree (back i) t s := by
  intro v u hv
  have h' := undo (back i) hv
  rw [twice] at h'
  exact (h u v h').symm

lemma tag_inverse {B : Window A} {i : Dir A} {s t : Tag B H}
    (h : linkedTags i s t) : linkedTags (back i) t s := by
  obtain ⟨π,h⟩ := h
  refine ⟨π.symm,fun v u hu => ?_⟩
  have h' := undo (back i) hu
  rw [twice] at h'
  obtain ⟨h₁,h₂⟩ := h u v h'
  exact ⟨π.symm_apply_eq.mpr h₁.symm, by rw [twice,ne_eq,h₂,ne_eq,not_not]⟩

end Tree

end Virtual

end FiberBound
