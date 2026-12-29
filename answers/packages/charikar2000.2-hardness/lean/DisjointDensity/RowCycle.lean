module

public import DisjointDensity.Rows
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

namespace Rows

abbrev Slot (w : ℕ) := Fin w × Bool

variable {w k : ℕ}

def shift (j : Fin w) (x : Slot w) : Slot w :=
  (if x.2 then x.1+j else x.1-j, !x.2)

def around (k : ℕ) (x y : Slot w) := ∃ j : Fin w, j.val+1 < k ∧ y = shift j x

theorem aroundColor {p q : Slot w} (h : around k p q) : p.2 ≠ q.2 := by
  obtain ⟨j,_,rfl⟩ := h
  simp [shift]

variable [NeZero w]

theorem aroundSimple : Simple (around (w := w) k) := by
  refine ⟨fun _ h => aroundColor h rfl,?_⟩
  rintro ⟨i,b⟩ _ ⟨j,hj,rfl⟩
  exact ⟨j,hj,by cases b <;> simp [shift]⟩

theorem aroundDegree (hw : k ≤ w) (x : Slot w) : #(univ.filter (around k x)) = k-1 := by
  let f : Fin (k-1) ↪ Fin w := Fin.castLEEmb (by omega)
  have he : (univ : Finset (Slot w)).filter (around k x) =
      (univ : Finset (Fin (k-1))).image (fun i => shift (f i) x) := by
    ext y
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨_,j,hj,rfl⟩
      exact ⟨⟨j.val,by omega⟩,mem_univ _,rfl⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨mem_univ _,f i,by change i.val+1 < k; omega,rfl⟩
  rw [he,card_image_of_injective,card_fin]
  intro i j hij
  apply f.injective
  have h := congrArg Prod.fst hij
  by_cases hx : x.2 <;> simpa [shift,hx] using h

def successor (x : Slot w) : Slot w := (if x.2 then x.1+1 else x.1,!x.2)

theorem stepArc (hk : 3 ≤ k) (x : Slot w) : around k x (successor x) := by
  rcases x with ⟨i,_|_⟩
  · exact ⟨0,by simp;omega,by simp [successor,shift]⟩
  · exact ⟨1,by rw [Fin.val_one']; have := Nat.mod_le 1 w; omega,rfl⟩

theorem noReturn (hw : 2 ≤ w) (x : Slot w) : successor (successor x) ≠ x := by
  have hn : (1 : Fin w) ≠ 0 := by
    intro he
    have hh := congrArg Fin.val he
    rw [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt hw] at hh
    omega
  rcases x with ⟨i,_|_⟩ <;> simp [successor,hn]

open Fin.NatCast in
theorem leaves (P : Slot w → Prop) (x y : Slot w) (hx : P x) (hy : ¬ P y) :
    ∃ z, P z ∧ ¬ P (successor z) := by
  by_contra! h
  rcases x with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  have go (n : ℕ) : P (i+1+n,false) ∧ P (i+1+n,true) := by
    induction n with
    | zero =>
      have hp : P (i+1,false) := by
        cases b
        · exact h _ (h _ hx)
        · exact h _ hx
      exact by simpa using (show P (i+1,false) ∧ P (i+1,true) from ⟨hp,h _ hp⟩)
    | succ n ih =>
      have hp : P (i+1+n+1,false) := h _ ih.2
      rw [Nat.cast_succ,← add_assoc]
      exact ⟨hp,h _ hp⟩
  have hh := go (j-(i+1)).val
  have hv : ((j-(i+1)).val : Fin w) = j-(i+1) := by
    ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (Fin.isLt _)]
  rw [hv, add_sub_cancel] at hh
  cases c
  · exact hy hh.1
  · exact hy hh.2


theorem memRowPart {V I : Type} {S : Finset (Grid V I)} {r : V × I} {x : Grid V I} :
    x ∈ rowPart S r ↔ x ∈ S ∧ x.1 = r := mem_filter

variable {V : Type} [Fintype V] {J : Arc (Grid V (Slot w))}

local instance (priority := high) slotDec : DecidableEq (Slot w) :=
  Classical.typeDecidableEq _

theorem rowCross (hk : 3 ≤ k) (hw : k ≤ w)
    (h : ∀ (r : V × Slot w) x y, around k x y → J (r,x) (r,y))
    (S : Finset (Grid V (Slot w))) (r : V × Slot w)
    (hs : (rowPart S r).Nonempty) (ht : (rowPart Sᶜ r).Nonempty) :
    2 ≤ edges J (rowPart S r) (rowPart Sᶜ r) := by
  obtain ⟨⟨r',x⟩,hx⟩ := hs
  obtain ⟨⟨r'',y⟩,hy⟩ := ht
  obtain ⟨hx,he⟩ := memRowPart.mp hx
  obtain ⟨hy,he'⟩ := memRowPart.mp hy
  change r' = r at he
  change r'' = r at he'
  subst r' r''
  replace hy := mem_compl.mp hy
  obtain ⟨p,hp,hp'⟩ := leaves (fun z => (r,z) ∈ S) x y hx hy
  obtain ⟨q,hq,hq'⟩ := leaves (fun z => (r,z) ∉ S) y x hy (not_not.mpr hx)
  let A := ((rowPart S r) ×ˢ (rowPart Sᶜ r)).filter fun e => J e.1 e.2
  have h₁ : ((r,p),(r,successor p)) ∈ A := mem_filter.mpr ⟨mem_product.mpr
    ⟨memRowPart.mpr ⟨hp,rfl⟩,memRowPart.mpr ⟨mem_compl.mpr hp',rfl⟩⟩, h _ _ _ (stepArc hk _)⟩
  have h₂ : ((r,successor q),(r,q)) ∈ A := mem_filter.mpr ⟨mem_product.mpr
    ⟨memRowPart.mpr ⟨not_not.mp hq',rfl⟩,memRowPart.mpr ⟨mem_compl.mpr hq,rfl⟩⟩,
      h _ _ _ (aroundSimple.2 _ _ (stepArc hk _))⟩
  change 2 ≤ #A
  by_contra! heq
  have he := card_le_one.mp (show #A ≤ 1 by omega) _ h₁ _ h₂
  have h₃ : p = successor q := congrArg (fun e => e.1.2) he
  have h₄ : successor p = q := congrArg (fun e => e.2.2) he
  exact noReturn (by omega) q (by rw [← h₃,h₄])

end Rows

end DisjointDensity
