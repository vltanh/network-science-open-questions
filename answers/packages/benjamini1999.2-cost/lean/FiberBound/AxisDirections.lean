module

public import FiberBound.AxisDefs
public import FiberBound.VTree

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

open Virtual Virtual.Tree

@[simp] lemma vert_inv (d : Bool) : (vert d)⁻¹ = vert (!d) := by
  rw [vert,inv_letter]
  rfl

lemma walk_pow (x : Words) (d : Dir Bool) (n : ℕ)
    (hx : route x ≠ some (back d)) (hn : 0 < n) :
    route (x * letter d ^ n) = some d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pow_succ,← mul_assoc,branch]
    by_cases h : n = 0
    · simpa [h]
    rw [ih (Nat.pos_of_ne_zero h)]
    cases d with
    | mk i j => cases j <;> simp [back]

lemma horiz_last (n : ℕ) : ∀ d, route (horiz^n) ≠ some (true,d) := by
  intro d
  by_cases hn : n = 0
  · simp [hn]
  have h := walk_pow 1 (false,true) n (by simp) (Nat.pos_of_ne_zero hn)
  rw [one_mul] at h
  change route (horiz^n) = _ at h
  simp [h]

lemma horiz_inj : Function.Injective fun n : ℕ => horiz ^ n := by
  intro i j he
  have aux (m n : ℕ) (hm : m < n) (h : horiz^m = horiz^n) : False := by
    have hpow : horiz^(n-m) = 1 := by
      apply mul_left_cancel (a := horiz^m)
      rw [← pow_add, Nat.add_sub_of_le hm.le, mul_one, h]
    exact FreeGroup.of_ne_one false
      (pow_left_injective (Nat.sub_pos_of_lt hm).ne' (hpow.trans (one_pow _).symm))
  exact le_antisymm (le_of_not_gt fun h => aux _ _ h he.symm)
    (le_of_not_gt fun h => aux _ _ h he)

lemma via_jump (i j : ℕ) (d : Bool) :
    route (jump i j d * horiz^i) = some (true,d) := by
  rw [jump,inv_mul_cancel_right,vert,branch]
  exact horiz_last j _

lemma vert_unique (X : Words) {i j : ℕ} {d e : Bool}
    (h : route (X*horiz^i) = some (true,d))
    (g : route (X*horiz^j) = some (true,e)) :
    i = j ∧ d = e := by
  have aux {m n : ℕ} {s t : Bool} (h₁ : route (X*horiz^m) = some (true,s))
      (h₂ : route (X*horiz^n) = some (true,t)) (hlt : m < n) : False := by
    have h₃ := walk_pow (X*horiz^m) (false,true) (n-m) (by simp [h₁,back])
      (Nat.sub_pos_of_lt hlt)
    change route (X*horiz^m * horiz^(n-m)) = _ at h₃
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hlt.le,h₂] at h₃
    simp at h₃
  have heq := le_antisymm (le_of_not_gt (aux g h)) (le_of_not_gt (aux h g))
  subst j
  exact ⟨rfl,by simpa [h] using g⟩

lemma jump_inj {i j m n : ℕ} {d e : Bool}
    (h : jump i j d = jump m n e) : i = m ∧ j = n ∧ d = e := by
  have h₁ := via_jump i j d
  rw [h] at h₁
  obtain ⟨rfl,rfl⟩ := vert_unique _ h₁ (via_jump m n e)
  exact ⟨rfl,horiz_inj (mul_right_cancel (mul_right_cancel h)),rfl⟩

lemma jump_ne (i j : ℕ) (d : Bool) : jump i j d ≠ 1 := by
  intro h
  have he := via_jump i j d
  rw [h,one_mul] at he
  exact horiz_last _ _ he

@[simp] lemma jump_inv (i j : ℕ) (d : Bool) : (jump i j d)⁻¹ = jump j i (!d) := by
  simp [jump,mul_assoc]

end Axis

end FiberBound
