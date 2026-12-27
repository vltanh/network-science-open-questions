module

public import BalancedExchange.PatchBound
public import BalancedExchange.Metric

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [DecidableEq B] [Fintype B] {i j : B} {n : ℕ}

def zeroOne (n : ℕ) (i j : B) (u v : B × Fin n) : ℝ :=
  if u = v ∨ ∃ S ∈ patches n i j, u ∈ S ∧ v ∈ S then 0 else 1

theorem zeroOne_rep (i j : B) (n : ℕ) :
    Represents (zeroOne n i j) (fun _ => 1/2) (patches n i j) (fun _ => 1) := by
  intro u v ne
  by_cases hit : ∃ S ∈ patches n i j, u ∈ S ∧ v ∈ S
  · obtain ⟨S, hs, us, vs⟩ := hit
    rw [zeroOne, ite_eq_left (Or.inr ⟨S, hs, us, vs⟩), sum_eq_single_of_mem S hs,
      ite_eq_left ⟨us, vs⟩]
    · norm_num
    · intro T ht neq
      exact ite_eq_right fun h => neq (patches_disjoint ht hs h.1 us)
  · rw [zeroOne, ite_eq_right (not_or.mpr ⟨ne, hit⟩), sum_eq_zero]
    · norm_num
    · exact fun S hs => ite_eq_right fun h => hit ⟨S, hs, h⟩

def caps (i j a b : B) : ℝ := reward i j a b + reward i j b a

omit [Fintype B] in
theorem caps_pos (i j a b : B) : 0 ≤ caps i j a b := by
  unfold caps reward
  split_ifs <;> norm_num

theorem caps_sum (i j : B) : ∑ a, ∑ b, caps i j a b = 4 := by
  have e (a b : B) : reward i j a b = if a = i then if b = j then 2 else 0 else 0 := by
    unfold reward
    split_ifs <;> grind
  simp only [caps, sum_add_distrib]
  rw [sum_comm (f := fun a b => reward i j b a)]
  simp [e]
  norm_num

theorem caps_bound (ne : i ≠ j) (n : ℕ) :
    Bounds (zeroOne n i j) row (caps i j) := by
  intro u v
  rw [cost_difference (zeroOne_rep i j n) (rows_balanced n)
    (balanced_exchange (rows_balanced n) u v), energy, energy, ← sum_sub_distrib, caps]
  apply le_trans _ (add_le_add (bonus_le i j u v) (bonus_le i j v u))
  rw [← sum_add_distrib]
  refine sum_le_sum fun S hs => ?_
  obtain ⟨t, _, rfl⟩ := mem_image.mp hs
  simpa only [one_mul] using bonus_bound ne u v t

theorem witness_gap (ne : i ≠ j) (n : ℕ) :
    cut (zeroOne n i j) row - cut (zeroOne n i j) (striped i j) = 2 * (↑(n / 2 : ℕ) : ℝ) := by
  rw [cost_difference (zeroOne_rep i j n) (rows_balanced n)
    (stripes_balanced n i j), energy, energy, ← sum_sub_distrib, patches,
    sum_image (patch_inj i j).injOn]
  simp only [one_mul, patch_gap ne, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The coefficient is attained on a zero-one instance, for any labels
    with a distinguished pair and any block size. See `thm:sharp-gap`. -/
theorem sharp_gap (ne : i ≠ j) (n : ℕ) :
    ∃ (w : (B × Fin n) → (B × Fin n) → ℝ) (p q : (B × Fin n) → B) (g : B → B → ℝ),
      (∀ u v, w u v = w v u) ∧ (∀ u, w u u = 0) ∧ (∀ u v, w u v = 0 ∨ w u v = 1) ∧
      StrongTriangle w ∧ FourPoint w ∧ Balanced p n ∧ Balanced q n ∧ (∀ a b, 0 ≤ g a b) ∧ Bounds w p g ∧
      (∀ u v, g u v = if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then 2 else 0) ∧
      (∑ a, ∑ b, g a b) = 4 ∧ cut w p - cut w q = 2 * (↑(n / 2 : ℕ) : ℝ) ∧
      (∀ r : B × Fin n → B, Balanced r n → cut w q ≤ cut w r) := by
  have sym (u v : B × Fin n) : zeroOne n i j u v = zeroOne n i j v u := by
    unfold zeroOne
    split_ifs <;> grind
  have rep := zeroOne_rep i j n
  have lam := patches_lam n i j
  have pos : ∀ _ ∈ patches n i j, (0:ℝ) ≤ 1 := by intros; norm_num
  refine ⟨zeroOne n i j, row, striped i j, caps i j, sym, fun u => by simp [zeroOne],
    fun u v => by unfold zeroOne; split <;> simp, flat_triangle sym rep lam pos, four_of_rep sym rep lam pos,
    rows_balanced _, stripes_balanced n i j, caps_pos i j, caps_bound ne n,
    ?_, caps_sum .., witness_gap ne n, fun r hr => ?_⟩
  · intro u v
    unfold caps reward
    split_ifs <;> grind
  let : Nonempty B := ⟨i⟩
  have le := gap rep lam pos (rows_balanced n) hr (caps_pos i j) (caps_bound ne n)
  rw [caps_sum] at le
  linarith [witness_gap ne n]

end BalancedExchange
