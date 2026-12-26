module

public import TuranTriples.Weights

@[expose] public section

namespace TuranTriples

open Finset

variable {X Y A B : Type} {e : Rule X} {f : Rule Y} {a b : ℕ} {u v : ℚ}

/-- Take only internal triples. The A and B coordinates control the relative masses. -/
def together (A B : Type) (e : Rule X) (f : Rule Y) : Rule ((A × X) ⊕ (B × Y))
  | .inl x, .inl y, .inl z => e x.2 y.2 z.2
  | .inr x, .inr y, .inr z => f x.2 y.2 z.2
  | _, _, _ => false

theorem together_symm (he : Symm e) (hf : Symm f) :
    Symm (together A B e f) where
  left x y z := by
    cases x <;> cases y <;> cases z <;> first | rfl | exact he.left _ _ _ | exact hf.left _ _ _
  right x y z := by
    cases x <;> cases y <;> cases z <;> first | rfl | exact he.right _ _ _ | exact hf.right _ _ _

theorem together_cap [Nonempty X] [Nonempty Y] (he : Capacity e a) (hf : Capacity f b) :
    Capacity (together A B e f) (a+b) := by
  intro n h s hs
  let p (i : Fin n) := (h i).isLeft = true
  let l : Fin n → X := fun i => (h i).elim Prod.snd (fun _ => Classical.arbitrary X)
  let r : Fin n → Y := fun i => (h i).elim (fun _ => Classical.arbitrary Y) Prod.snd
  have hl : Avoids e l (s.filter p) := by
    intro i hi j hj k hk hij hik hjk
    obtain ⟨hi,hil⟩ := mem_filter.mp hi
    obtain ⟨hj,hjl⟩ := mem_filter.mp hj
    obtain ⟨hk,hkl⟩ := mem_filter.mp hk
    have hit := hs i hi j hj k hk hij hik hjk
    unfold p at hil hjl hkl
    unfold l
    cases hi' : h i <;> cases hj' : h j <;> cases hk' : h k <;>
      simp_all only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.false_eq_true, together, Sum.elim_inl]
  have hr : Avoids f r (s.filter (fun i => ¬p i)) := by
    intro i hi j hj k hk hij hik hjk
    obtain ⟨hi,hil⟩ := mem_filter.mp hi
    obtain ⟨hj,hjl⟩ := mem_filter.mp hj
    obtain ⟨hk,hkl⟩ := mem_filter.mp hk
    have hit := hs i hi j hj k hk hij hik hjk
    unfold p at hil hjl hkl
    unfold r
    cases hi' : h i <;> cases hj' : h j <;> cases hk' : h k <;>
      simp_all only [Sum.isLeft_inl, Sum.isLeft_inr, not_true_eq_false, together, Sum.elim_inr]
  rw [← card_filter_add_card_filter_not p]
  exact Nat.add_le_add (he _ _ hl) (hf _ _ hr)

theorem together_count [Fintype A] [Fintype B] [Fintype X] [Fintype Y] :
    count (together A B e f) =
      Fintype.card A ^ 3 * count e + Fintype.card B ^ 3 * count f := by
  simp only [count, Fintype.sum_sum_type, together, Bool.toNat_false, sum_const_zero,
    add_zero, zero_add, Fintype.sum_prod_type, sum_const, card_univ, smul_eq_mul,
    ← mul_sum]
  ring


theorem Block.add (ha : 0 < a) (hx : Block a u) (hy : Block b v) :
    Block (a+b) (u+v) := by
  obtain ⟨X, fx, nx, e, he, ce, rfl⟩ := hx
  obtain ⟨Y, fy, ny, f, hf, cf, rfl⟩ := hy
  let : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  let A := Fin a × Y
  let B := Fin b × X
  let : Nonempty ((A × X) ⊕ (B × Y)) :=
    ⟨.inl (Classical.arbitrary (A × X))⟩
  refine ⟨_, inferInstance, inferInstance, together A B e f, together_symm he hf,
    together_cap ce cf, ?_⟩
  simp only [density_count, together_count, A, B, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  have hsum : 0 < (a : ℚ)+b := by positivity
  rw [show (a : ℚ) * (Fintype.card Y : ℚ) * Fintype.card X +
      b * (Fintype.card X : ℚ) * Fintype.card Y =
      ((a : ℚ)+b) * Fintype.card X * Fintype.card Y by ring]
  field_simp

/-- Include the empty disjoint union as an identity. -/
def Pack (a : ℕ) (u : ℚ) : Prop := (a = 0 ∧ u = 0) ∨ (0 < a ∧ Block a u)

theorem Pack.add (hx : Pack a u) (hy : Pack b v) : Pack (a+b) (u+v) := by
  rcases hx with ⟨rfl,rfl⟩ | ⟨ha,hx⟩
  · simpa using hy
  rcases hy with ⟨rfl,rfl⟩ | ⟨_,hy⟩
  · simpa using (show Pack a u from Or.inr ⟨ha,hx⟩)
  exact Or.inr ⟨by omega, hx.add ha hy⟩

theorem copies (ha : 0 < a) (hx : Block a u) (r : ℕ) : Pack (a*r) (u*r) := by
  induction r with
  | zero => exact Or.inl (by simp)
  | succ r ih =>
    rw [Nat.mul_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.add (Or.inr ⟨ha,hx⟩)

theorem Pack.nonempty (hx : Pack a u) (ha : 0 < a) : Block a u := by
  rcases hx with ⟨h,_⟩ | ⟨_,h⟩
  · omega
  exact h

end TuranTriples
