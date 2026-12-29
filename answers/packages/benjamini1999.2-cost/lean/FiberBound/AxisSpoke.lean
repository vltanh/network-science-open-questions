module

public import FiberBound.AxisTrack

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Track

open Triple Lists

open Token
open Virtual (letter)
open Virtual.Tree (route)

def index (h : Bool) : ℕ := if h then 2 else 1

def spoke (z : Words) (j : ℕ) (d h : Bool) : Gate :=
  (vert d ^ index h * (horiz^j*z),!d)

lemma h_axis (d : Bool) : height false (vert d) = 0 := by
  cases d
  · rw [show vert false = (vert true)⁻¹ from (vert_inv true).symm,height_inv,height_vert]
    simp
  simp

lemma b_axis (d : Bool) : height true (vert d) = if d then 1 else -1 := by
  cases d
  · rw [show vert false = (vert true)⁻¹ from (vert_inv true).symm,height_inv,height_vert]
    simp
  simp

lemma spoke_inj (z : Words) :
    Function.Injective (fun p : ℕ × Bool × Bool => spoke z p.1 p.2.1 p.2.2) := by
  rintro ⟨j,d,h⟩ ⟨i,c,g⟩ he
  change spoke z j d h = spoke z i c g at he
  have hd := congrArg Prod.snd he
  simp [spoke] at hd
  subst c
  have hi := congrArg (fun p => height false p.1) he
  simp [spoke,h_axis] at hi
  subst j
  have hl := congrArg (fun p => height true p.1) he
  cases d <;> cases h <;> cases g <;> simp [spoke,index,
    show height true (vert false) = -1 from b_axis false] at hl ⊢

lemma inverse_along (j : ℕ) (d : Bool) :
    route ((horiz^j)⁻¹) ≠ some (true,d) := by
  by_cases hj : j=0
  · simp [hj]
  have he := walk_pow 1 (false,false) j (by simp) (Nat.pos_of_ne_zero hj)
  rw [one_mul] at he
  have hh : horiz⁻¹ = letter (false,false) := Virtual.Tree.inv_letter (false,true)
  rw [←inv_pow,hh,he]
  simp

lemma spoke_toward (z : Words) (j : ℕ) (d h : Bool) : toward z (spoke z j d h) := by
  rw [toward,spoke,mul_inv_rev,mul_inv_rev,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,
    ←inv_pow (vert d),vert_inv]
  apply walk_pow _ (true,!d)
  · exact inverse_along _ _
  cases h <;> decide

lemma to_axis (z : Words) (j : ℕ) (d : Bool) :
    (turn (spoke z j d false)).1 = horiz^j*z := by
  simp only [turn,spoke,index,Bool.false_eq_true,ite_false,pow_one,←vert_inv d,inv_mul_cancel_left]

lemma to_pair (z : Words) (j : ℕ) (d : Bool) :
    (turn (spoke z j d true)).1 = (spoke z j d false).1 := by
  simp only [turn,spoke,index,Bool.false_eq_true,ite_false,ite_true,pow_one,
    ←vert_inv d,pow_two,mul_assoc,inv_mul_cancel_left]

variable {n j : ℕ}

def armSlots (n : ℕ) (z : Words) (j : ℕ) (d h : Bool) :=
  slots A₀ (segment n z hub) (spoke z j d h).1

lemma pair_slots (z : Words) (hj : j < n) (d : Bool) :
    2 ≤ (armSlots n z j d false).card := by
  apply one_lt_card.mpr
  refine ⟨1,mem_slots.mpr ⟨by simp [A₀],?_⟩,
    3,mem_slots.mpr ⟨by simp [A₀],?_⟩,by decide⟩
  · simpa [location,spoke,index,offset,stride,point,mul_assoc] using
      member (z:=z) (q:=hub) (t:=d2 d) (token_in.mpr rfl) hj
  simpa [location,spoke,index,offset,stride,point,mul_assoc] using
    member (z:=z) (q:=hub) (t:=d4 d) (token_in.mpr rfl) hj

lemma leaf_slots (z : Words) (hj : j < n) (d : Bool) :
    1 ≤ (armSlots n z j d true).card := by
  apply card_pos.mpr
  refine ⟨0,mem_slots.mpr ⟨by simp [A₀],?_⟩⟩
  simpa [location,spoke,index,offset,stride,pow_two] using
    member (z:=z) (q:=hub) (t:=s2 d) (token_in.mpr rfl) hj

lemma arm_in (z : Words) (hj : j < n) (d h : Bool) :
    spoke z j d h ∈ gates A₀ (segment n z hub) z := by
  refine mem_gates.mpr ⟨card_pos.mp ?_,spoke_toward _ _ _ _⟩
  cases h
  · exact lt_of_lt_of_le (by decide) (pair_slots z hj d)
  exact leaf_slots z hj d

def occ (n j : ℕ) := #{i ∈ A₀ | j+i<n}

lemma axis_slots (n j : ℕ) (z : Words) :
    occ n j ≤ (slots A₀ (segment n z hub) (horiz^j*z)).card := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,hj⟩ := mem_filter.mp hi
  refine mem_slots.mpr ⟨hi,?_⟩
  simpa [point,location,stride,offset,←mul_assoc,←pow_add,add_comm] using
    member (z:=z) (q:=hub) (t:=hub) (token_in.mpr rfl) hj

lemma occ_sum (n : ℕ) :
    (∑ j ∈ range n, occ n j) = n+(n-1)+(n-3) := by
  have h (i : ℕ) : {j ∈ range n | j+i < n} = range (n-i) := by
    ext j; simp only [mem_filter,mem_range]; omega
  unfold occ
  simp only [card_filter]
  rw [sum_comm]
  simp only [←card_filter,h,card_range]
  simp [A₀,add_assoc]

end Track

end Axis

end FiberBound
