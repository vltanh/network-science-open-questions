module

public import FiberBound.AxisLayer

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Layer

def spans (n j : ℕ) := (range n).filter fun l => j+1=l ∨ l+1=j

lemma sum_mod {n : ℕ} [NeZero n] (f : ℕ → ℝ) :
    (∑ t : ZMod n, f t.val) = ∑ j ∈ range n, f j := by
  refine sum_nbij ZMod.val (fun a _ => mem_range.mpr (ZMod.val_lt a))
    (ZMod.val_injective _).injOn ?_ (fun _ _ => rfl)
  intro j hj
  exact ⟨j,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hj)⟩

lemma step_sum (n : ℕ) :
    (∑ j ∈ range n, #{l ∈ range n | j+1=l}) = n-1 := by
  have h : {j ∈ range n | j+1 < n} = range (n-1) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  simp only [card_filter,sum_ite_eq,mem_range]
  rw [←sum_filter,h,sum_const,card_range]
  simp

lemma span_sum (n : ℕ) [NeZero n] :
    (∑ t : ZMod n, ((spans n t.val).card:ℝ)) = 2*((n:ℝ)-1) := by
  rw [sum_mod (fun j => ((spans n j).card:ℝ))]
  have h (j : ℕ) :
      (spans n j).card = #{l ∈ range n | j+1=l} + #{l ∈ range n | l+1=j} := by
    rw [spans,filter_or,card_union_of_disjoint]
    refine disjoint_left.mpr fun a h₁ h₂ => ?_
    have := (mem_filter.mp h₁).2
    have := (mem_filter.mp h₂).2
    omega
  have hf : (∑ j ∈ range n, #{l ∈ range n | l+1=j}) = n - 1 := by
    conv_rhs => rw [←step_sum n]
    simp only [card_filter]
    rw [sum_comm]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [h,←Nat.cast_sum,sum_add_distrib,hf,step_sum]
  rw [Nat.cast_add,Nat.cast_sub hn,Nat.cast_one,two_mul]

variable {A B : Finset ℕ} {P n : ℕ}

lemma forward {i p : ℕ} (hi : i ∈ A) (hp : p ∈ A) (z : Words) (j : ℕ) :
    adjacent A (node z j i) (node z (j+1) p) := by
  have h : (node z (j+1) p).1 = jump i p true * (node z j i).1 := by
    simp [node,point,jump,pow_succ',mul_assoc]
  rw [adjacent,h,mul_inv_cancel_right]
  exact jump_mem hi hp _

lemma lower_node (h : B ⊆ A) (z : Words) (n j : ℕ) {i : ℕ} (hi : i ∈ B) :
    ((spans n j).card:ℝ)*B.card ≤ induced (adjacent A) (array B n z) (node z j i) := by
  have hs : ((spans n j) ×ˢ B).image (fun p => node z p.1 p.2) ⊆
      (array B n z).filter (adjacent A (node z j i)) := by
    intro w hw
    obtain ⟨⟨l,p⟩,hm,rfl⟩ := mem_image.mp hw
    obtain ⟨hl,hp⟩ := mem_product.mp hm
    obtain ⟨hl',he⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨array_mem (mem_range.mp hl') hp,?_⟩
    change j+1=l ∨ l+1=j at he
    rcases he with h₁|h₂
    · subst l
      exact forward (h hi) (h hp) _ _
    subst j
    have hf := jumps_inv (forward (h hp) (h hi) z l)
    rw [mul_inv_rev,inv_inv] at hf
    exact hf
  have hc := card_le_card hs
  rw [card_image_of_injective _ (node_inj z),card_product] at hc
  unfold induced
  exact_mod_cast hc

lemma at_root [NeZero n] (h₀ : 0 ∈ A) (T : Set ℤ) (s : State P n) :
    ((spans n s.2.val).card:ℝ)*(block A T s.1).card ≤
    induced (adjacent A) (classes A T s (frame 1)) (frame 1) := by
  have h := lower_node (sub h₀ T (shiftAt s (frame 1)).1)
    (key A T s (frame 1)) n (shiftAt s (frame 1)).2.val
    (pos_mem A T (shiftAt s (frame 1)).1)
  have hs : shiftAt s (frame 1) = s := by
    ext <;> simp [shiftAt,phase,frame]
  rw [key_pos] at h
  rw [classes]
  simpa only [hs] using h

end Layer

end Axis

end FiberBound
