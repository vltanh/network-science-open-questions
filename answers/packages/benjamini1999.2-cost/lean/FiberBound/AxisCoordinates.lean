module

public import FiberBound.AxisGates

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

open Multiplicative

/-- Exponent sum of one of the free generators. -/
def height (i : Bool) (x : Words) : ℤ :=
  toAdd (FreeGroup.lift (fun j : Bool => ofAdd (if j = i then (1:ℤ) else 0)) x)

@[simp] lemma height_mul (i : Bool) (x y : Words) :
    height i (x*y) = height i x + height i y := by
  simp [height]

@[simp] lemma height_inv (i : Bool) (x : Words) : height i x⁻¹ = -height i x := by
  simp [height]

@[simp] lemma height_one (i : Bool) : height i 1 = 0 := by
  simp [height]

@[simp] lemma height_pow (i : Bool) (x : Words) (n : ℕ) :
    height i (x^n) = n * height i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,height_mul,ih,Nat.cast_succ,add_mul,one_mul]

@[simp] lemma height_horiz (i : Bool) :
    height i horiz = if i = false then 1 else 0 := by
  cases i <;> simp [height,horiz]

@[simp] lemma height_vert (i : Bool) :
    height i (vert true) = if i = true then 1 else 0 := by
  change height i (FreeGroup.of true) = _
  cases i <;> simp [height]

def node (x : Words) (j i : ℕ) := point (vert true^j*x) i

@[simp] lemma node_horiz (x : Words) (j i : ℕ) :
    height false (node x j i).1 = i + height false x := by
  simp [node,point]

@[simp] lemma node_vert (x : Words) (j i : ℕ) :
    height true (node x j i).1 = j + height true x := by
  simp [node,point]

lemma node_inj (x : Words) : Function.Injective (fun p : ℕ × ℕ => node x p.1 p.2) := by
  rintro ⟨j,i⟩ ⟨n,m⟩ h
  change node x j i = node x n m at h
  refine Prod.ext ?_ ?_
  · simpa using congrArg (fun v => height true v.1) h
  · simpa using congrArg (fun v => height false v.1) h

def array (A : Finset ℕ) (n : ℕ) (x : Words) :=
  ((range n) ×ˢ A).image fun p => node x p.1 p.2

lemma array_card (A : Finset ℕ) (n : ℕ) (x : Words) :
    (array A n x).card = n*A.card := by
  rw [array,card_image_of_injective _ (node_inj x),card_product,card_range]

lemma array_mem {A : Finset ℕ} {n j i : ℕ} {x : Words} (hj : j < n) (hi : i ∈ A) :
    node x j i ∈ array A n x :=
  mem_image.mpr ⟨(j,i),mem_product.mpr ⟨mem_range.mpr hj,hi⟩,rfl⟩

def base (x : Words) (j i : ℕ) := (vert true^j)⁻¹ * ((horiz^i)⁻¹*x)

@[simp] lemma recover_point (v : Point) (j i : ℕ) :
    node (base v.1 j i) j i = v := by
  simp [base,node,point]

@[simp] lemma recover_base (x : Words) (j i : ℕ) :
    base (node x j i).1 j i = x := by
  simp [base,node,point]

end Axis

end FiberBound
