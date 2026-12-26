module

public import BalancedNets.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quantitative transfer inequality. Count placements of one label in the seed
set and the other in the target set. -/

public section

namespace BalancedNets

open Finset Function

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma count_vertex (U : Finset V) (σ : Equiv.Perm V) :
    ∑ x, bit (σ x ∈ U) = (U.card : ℝ) := by
  rw [Equiv.sum_comp σ (fun x => bit (x ∈ U))]
  have h (x : V) : bit (x ∈ U) = if x ∈ U then (1 : ℝ) else 0 := by
    by_cases hx : x ∈ U <;> simp [hx]
  simp only [h, sum_boole, filter_mem_eq_inter, univ_inter]

private lemma count_pair (S T : Finset V) (hst : Disjoint S T)
    {i j : V} (hij : i ≠ j) :
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
      (∑ σ : Equiv.Perm V, bit (σ i ∈ S ∧ σ j ∈ T)) =
      (Fintype.card (Equiv.Perm V) : ℝ) * ((S.card : ℝ) * T.card) := by
  let c := ∑ σ : Equiv.Perm V, bit (σ i ∈ S ∧ σ j ∈ T)
  have h (x y : V) : (∑ σ : Equiv.Perm V, bit (σ x ∈ S ∧ σ y ∈ T)) =
      c - (if y = x then c else 0) := by
    by_cases hxy : y = x
    · subst y
      simp only [ite_true, sub_self]
      exact sum_eq_zero fun σ _ =>
        bit_of_false fun he => disjoint_left.mp hst he.1 he.2
    rw [ite_eq_right hxy, sub_zero]
    obtain ⟨τ, hi, hj⟩ := choose_places hij (Ne.symm hxy)
    apply Fintype.sum_equiv (Equiv.mulRight τ)
    intro σ
    change bit (σ x ∈ S ∧ σ y ∈ T) = bit ((σ * τ) i ∈ S ∧ (σ * τ) j ∈ T)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hi, hj]
  have inner (σ : Equiv.Perm V) : (∑ x, ∑ y, bit (σ x ∈ S ∧ σ y ∈ T)) =
      (S.card : ℝ) * T.card := by
    simp only [bit_and, ← mul_sum, ← sum_mul, count_vertex]
  calc
    _ = ∑ x : V, ∑ y : V, ∑ σ : Equiv.Perm V, bit (σ x ∈ S ∧ σ y ∈ T) := by
      simp only [h, Ne.symm hij, ite_false, sub_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
        nsmul_eq_mul]
      unfold c
      ring
    _ = ∑ x : V, ∑ σ : Equiv.Perm V, ∑ y : V, bit (σ x ∈ S ∧ σ y ∈ T) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      simp only [inner, sum_const, card_univ, nsmul_eq_mul]

omit [Fintype V] in
private lemma put_twice (d : V → ℕ) {i j : V} (a b : ℕ) :
    put (put d i j 0 0) i j a b = put d i j a b := by
  funext x
  simp only [put, update_apply]
  split_ifs <;> rfl

variable (p : Draw V)

/-- Quantitative improvement in the finite hitting probability at any positive horizon. -/
theorem transfer_bound (S T : Finset V) (hst : Disjoint S T) (t : ℕ) (htime : 0 < t)
    (d : V → ℕ) (i j : V) (hij : i ≠ j) (a b : ℕ) (hab : b ≤ a) :
    let q := cap p Tᶜ
    let m := ∑ x, put d i j 0 0 x
    (S.card : ℝ) * T.card * q ^ (m + b) * (1 - q) * (1 - q ^ (a - b)) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (chance p S T t (put d i j a (b + 1)) - chance p S T t (put d i j (a + 1) b)) := by
  intro q m
  let D := put d i j 0 0
  let K := (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)
  let P := (Fintype.card (Equiv.Perm V) : ℝ)
  let before := put d i j (a + 1) b
  let after := put d i j a (b + 1)
  have hP : 0 < P := Nat.cast_pos.mpr Fintype.card_pos
  have hv : 1 < Fintype.card V :=
    Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨i, j, hij⟩⟩
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
    (by exact_mod_cast (show 1 ≤ Fintype.card V by omega)))
  have hl (σ : Equiv.Perm V) :
      (bit (σ i ∈ S ∧ σ j ∈ T) + bit (σ j ∈ S ∧ σ i ∈ T)) *
        (q ^ m * gain a b q 1) ≤ difference p S T t (assign σ D) (σ i) (σ j) a b := by
    have he := difference_lower p S T hst htime (assign σ D) (σ.injective.ne hij) hab
    have hm : ∑ x, assign σ D x = m := σ.symm.sum_comp D
    rw [hm] at he
    exact he
  have he := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun σ _ => hl σ) hK
  rw [← sum_mul, sum_add_distrib, ← mul_assoc, mul_add, count_pair S T hst hij,
    count_pair S T hst (Ne.symm hij), sum_difference p S T t D hij] at he
  have hd :
      P * (chance p S T t after - chance p S T t before) =
        (∑ σ, loss p S T t (assign σ (put D i j (a + 1) b))) -
        (∑ σ, loss p S T t (assign σ (put D i j a (b + 1)))) := by
    unfold D
    rw [put_twice d, put_twice d]
    change P * ((1 - _ / P) - (1 - _ / P)) = _
    rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ hP.ne', mul_div_cancel₀ _ hP.ne']
    ring
  rw [← hd] at he
  apply le_of_mul_le_mul_left _ (show 0 < 2 * P by positivity)
  change _ ≤ 2 * P * (K * (chance p S T t after - chance p S T t before))
  unfold gain at he
  rw [pow_add]
  simp only [one_pow] at he
  unfold P at *
  linarith

/-- Interior avoidance probability suffices for a strict increase. -/
theorem hit_transfer_strict (S T : Finset V) (hs : S.Nonempty) (ht : T.Nonempty)
    (hst : Disjoint S T) (hq : 0 < cap p Tᶜ) (hq' : cap p Tᶜ < 1)
    (t : ℕ) (htime : 0 < t) (d : V → ℕ) (i j : V)
    (hij : i ≠ j) (a b : ℕ) (hab : b < a) :
    chance p S T t (put d i j (a + 1) b) <
      chance p S T t (put d i j a (b + 1)) := by
  refine lt_of_le_of_ne (hit_transfer p S T t d i j hij a b hab.le) fun he => ?_
  have hl := transfer_bound p S T hst t htime d i j hij a b hab.le
  have hp : 0 < cap p Tᶜ ^ (∑ x, put d i j 0 0 x) * gain a b (cap p Tᶜ) 1 :=
    mul_pos (pow_pos hq _) (gain_pos hab hq hq')
  have hst' := mul_pos (mul_pos (Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr hs))
    (Nat.cast_pos.mpr (card_pos.mpr ht))) hp
  dsimp only at hl
  rw [he, sub_self, mul_zero, pow_add] at hl
  simp only [gain, one_pow] at hst'
  linarith

/-- One non-seed with an interior chance of being a destination suffices. -/
theorem fraction_transfer_interior (S : Finset V) (hs : S.Nonempty) (x : V)
    (hx : x ∉ S) (hq : 0 < cap p {x}ᶜ) (hq' : cap p {x}ᶜ < 1)
    (t : ℕ) (htime : 0 < t) (d : V → ℕ) (i j : V)
    (hij : i ≠ j) (a b : ℕ) (hab : b < a) :
    fraction p S t (put d i j (a + 1) b) <
      fraction p S t (put d i j a (b + 1)) := by
  let : Nonempty V := ⟨i⟩
  apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr Fintype.card_pos)
  exact sum_lt_sum (fun v _ => hit_transfer p S {v} t d i j hij a b hab.le)
    ⟨x, mem_univ _, hit_transfer_strict p S {x} hs (singleton_nonempty x)
      (disjoint_singleton_right.mpr hx) hq hq' t htime d i j hij a b hab⟩

/-- Strict improvement of weak connectivity under positive singleton probabilities. -/
theorem fraction_transfer_strict (hp : p.Full) (S : Finset V)
    (hs : S.Nonempty) (hproper : S ≠ Finset.univ) (t : ℕ) (htime : 0 < t)
    (d : V → ℕ) (i j : V) (hij : i ≠ j) (a b : ℕ) (hab : b < a) :
    fraction p S t (put d i j (a + 1) b) <
      fraction p S t (put d i j a (b + 1)) := by
  have he : ∃ v, v ∉ S := by
    by_contra hn
    exact hproper (eq_univ_of_forall fun x => by_contra fun h => hn ⟨x, h⟩)
  obtain ⟨v, hv⟩ := he
  obtain ⟨x, hx⟩ := hs
  have hxv : x ≠ v := fun h => hv (h ▸ hx)
  exact fraction_transfer_interior p S ⟨x, hx⟩ v hv
    (cap_pos p hp _ ⟨x, by simp [hxv]⟩) (cap_lt p hp _ (x := v) (by simp))
    t htime d i j hij a b hab

end BalancedNets
