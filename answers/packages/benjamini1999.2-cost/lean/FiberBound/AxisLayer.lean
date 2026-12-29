module

public import FiberBound.AxisCoordinates
public import FiberBound.AxisPacking

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Layer

variable {A : Finset ℕ} {T : Set ℤ} {P n : ℕ}

lemma periodic_mem (ht : repeats T P) {x y : ℤ} (h : (x : ZMod P) = y) :
    x ∈ T ↔ y ∈ T := by
  have hp : Function.Periodic (fun z : ℤ => z ∈ T) (P:ℤ) := fun z => propext (ht z)
  obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp h)
  have he : y = x+d*(P:ℤ) := by linarith
  rw [he]
  exact Iff.symm (iff_of_eq (by simpa using hp.int_mul d x))

def pos (A : Finset ℕ) (T : Set ℤ) (u : ZMod P) : ℕ :=
  if h : hit A T u.val then h.choose else 0

def block (A : Finset ℕ) (T : Set ℤ) (u : ZMod P) : Finset ℕ :=
  if hit A T u.val then A else {0}

lemma sub (h₀ : 0 ∈ A) (T : Set ℤ) (u : ZMod P) : block A T u ⊆ A := by
  unfold block
  split
  · exact Subset.refl _
  exact singleton_subset_iff.mpr h₀

lemma pos_mem (A : Finset ℕ) (T : Set ℤ) (u : ZMod P) : pos A T u ∈ block A T u := by
  unfold pos block
  by_cases h : hit A T u.val
  · rw [dite_eq_left h,ite_eq_left h]
    exact h.choose_spec.1
  simp [h]

lemma rebuild [NeZero P] (hp : packing A T) (ht : repeats T P)
    (u v : ZMod P) {j : ℕ} (hj : j ∈ block A T u)
    (hv : v = u - pos A T u + j) : pos A T v = j ∧ block A T v = block A T u := by
  by_cases h : hit A T u.val
  · have hh : (u.val:ℤ)-pos A T u ∈ T := by
      rw [pos,dite_eq_left h]
      exact h.choose_spec.2
    have hj' : j ∈ A := by rwa [block,ite_eq_left h] at hj
    have hjt : (v.val:ℤ)-j ∈ T := by
      apply (periodic_mem ht _).mp hh
      push_cast
      rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,hv,add_sub_cancel_right]
    have ht' : hit A T v.val := ⟨j,hj',hjt⟩
    rw [pos,dite_eq_left ht',block,block,ite_eq_left ht',ite_eq_left h]
    exact ⟨hp _ _ ht'.choose_spec.1 _ hj' ht'.choose_spec.2 hjt,rfl⟩
  have hj' : j = 0 := by rwa [block,ite_eq_right h,mem_singleton] at hj
  have h₀ : pos A T u = 0 := by rw [pos,dite_eq_right h]
  rw [hv,hj',h₀]
  simp [h₀]

abbrev State (P n : ℕ) := ZMod P × ZMod n

def phase (P n : ℕ) (x : Words) : State P n :=
  (height false x,height true x)

def shiftAt (s : State P n) (v : Point) : State P n := s + phase P n v.1

def key (A : Finset ℕ) (T : Set ℤ) (s : State P n) (v : Point) :=
  base v.1 (shiftAt s v).2.val (pos A T (shiftAt s v).1)

def classes (A : Finset ℕ) (T : Set ℤ) (s : State P n) (v : Point) :=
  array (block A T (shiftAt s v).1) n (key A T s v)

@[simp] lemma key_pos (A : Finset ℕ) (T : Set ℤ) (s : State P n) (v : Point) :
    node (key A T s v) (shiftAt s v).2.val (pos A T (shiftAt s v).1) = v :=
  recover_point _ _ _

@[simp] lemma shiftAt_node (s : State P n) (z : Words) (j i : ℕ) :
    shiftAt s (node z j i) = shiftAt s (z,()) + ((i:ZMod P),(j:ZMod n)) := by
  ext <;> simp [shiftAt,phase,add_comm,add_left_comm]


lemma key_phase [NeZero n] (A : Finset ℕ) (T : Set ℤ) (s : State P n) (v : Point) :
    shiftAt s (key A T s v,()) = ((shiftAt s v).1-pos A T (shiftAt s v).1,0) := by
  have h := shiftAt_node s (key A T s v) (shiftAt s v).2.val (pos A T (shiftAt s v).1)
  rw [key_pos,ZMod.natCast_zmod_val] at h
  rw [eq_sub_iff_add_eq.mpr h.symm]
  ext <;> simp

lemma partition [NeZero P] [NeZero n] (hp : packing A T) (ht : repeats T P)
    (s : State P n) : cells (classes A T s) := by
  constructor
  · intro v
    have h := array_mem (x := key A T s v) (ZMod.val_lt (shiftAt s v).2)
      (pos_mem A T (shiftAt s v).1)
    rwa [key_pos] at h
  intro v w h
  obtain ⟨⟨j,i⟩,hm,rfl⟩ := mem_image.mp h
  obtain ⟨hj,hi⟩ := mem_product.mp hm
  let z := key A T s v
  have hs : shiftAt s (node z j i) =
      ((shiftAt s v).1-pos A T (shiftAt s v).1+i,(j:ZMod n)) := by
    rw [shiftAt_node,key_phase]
    ext <;> simp
  obtain ⟨hpos,hblock⟩ := rebuild hp ht (shiftAt s v).1 (shiftAt s (node z j i)).1
    hi (congrArg Prod.fst hs)
  have hv : (shiftAt s (node z j i)).2.val = j := by
    rw [hs]
    exact ZMod.val_natCast_of_lt (mem_range.mp hj)
  change array (block A T (shiftAt s (node z j i)).1) n (key A T s (node z j i)) =
    array (block A T (shiftAt s v).1) n z
  rw [hblock,key,hv,hpos,recover_base]

lemma shiftAt_mul (s : State P n) (x : Words) (v : Point) :
    shiftAt (s-phase P n x) (shift x v) = shiftAt s v := by
  ext <;> simp [shiftAt,phase,shift_apply,sub_eq_add_neg,add_assoc]

lemma classes_shift (A : Finset ℕ) (T : Set ℤ) (s : State P n) (x : Words) (v : Point) :
    classes A T (s-phase P n x) (shift x v) =
      (classes A T s v).map (shift x).toEmbedding := by
  have h : key A T (s-phase P n x) (shift x v) = key A T s v * x := by
    rw [key,key,shiftAt_mul]
    simp [base,shift_apply,mul_assoc]
  rw [classes,classes,shiftAt_mul,h,array,array,map_eq_image,image_image]
  apply image_congr
  intro p _
  simp [node,point,shift_apply,mul_assoc]

end Layer

end Axis

end FiberBound
