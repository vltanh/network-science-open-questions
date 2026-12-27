module

public import BalancedExchange.Patches

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [DecidableEq B] [Fintype B] {i j : B} {n : ℕ}

def patches (n : ℕ) (i j : B) := univ.image (patch (n := n) i j)

theorem patches_disjoint {S T : Finset (B × Fin n)} {u : B × Fin n}
    (hs : S ∈ patches n i j) (ht : T ∈ patches n i j) (su : u ∈ S) (tu : u ∈ T) : S = T := by
  obtain ⟨s, _, rfl⟩ := mem_image.mp hs
  obtain ⟨t, _, rfl⟩ := mem_image.mp ht
  rw [same_patch su tu]

theorem patches_lam (n : ℕ) (i j : B) : Hierarchy (patches n i j) := by
  intro S hs T ht
  by_cases eq : S = T
  · exact Or.inl (by rw [eq])
  · exact Or.inr (Or.inr (disjoint_left.mpr fun _ su tu => eq (patches_disjoint hs ht su tu)))

theorem patch_sum (i j : B) (u : B × Fin n) (f : Finset (B × Fin n) → Prop)
    [DecidablePred f] :
    (∑ S ∈ patches n i j, if u ∈ S ∧ f S then (1:ℝ) else 0) ≤ 1 := by
  rw [← sum_filter]
  have h : #((patches n i j).filter fun S => u ∈ S ∧ f S) ≤ 1 := by
    apply card_le_one.mpr
    intro S hs T ht
    rw [mem_filter] at hs ht
    exact patches_disjoint hs.1 ht.1 hs.2.1 ht.2.1
  simpa using (Nat.cast_le (α := ℝ) |>.mpr h)

def reward (i j a b : B) : ℝ := if a = i ∧ b = j then 2 else 0

def bonus (i j : B) (u v : B × Fin n) (S : Finset (B × Fin n)) : ℝ :=
  (if u ∈ S then 1 else 0) * reward i j (row u) (row v)

theorem bonus_le (i j : B) (u v : B × Fin n) :
    (∑ S ∈ patches n i j, bonus i j u v S) ≤ reward i j (row u) (row v) := by
  rw [show (∑ S ∈ patches n i j, bonus i j u v S) =
        (∑ S ∈ patches n i j, if u ∈ S then (1:ℝ) else 0) * reward i j (row u) (row v)
        from (sum_mul ..).symm]
  apply mul_le_of_le_one_left (by unfold reward; split <;> norm_num)
  simpa using patch_sum i j u (fun _ => True)

theorem lead (ne : i ≠ j) (a b : B) (t : Fin (n/2)) :
    2 * ((delta (block row a) (block row b) (patch i j t) : ℝ) - 1) ≤ reward i j a b := by
  simp only [delta, rows_patch ne, Int.cast_sub, reward, Nat.cast_ite,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  split_ifs <;> grind

theorem bonus_bound (ne : i ≠ j) (u v : B × Fin n) (t : Fin (n/2)) :
    square row (patch i j t) - square (exchange row u v) (patch i j t) ≤
      bonus i j u v (patch i j t) + bonus i j v u (patch i j t) := by
  have nn (a b : B × Fin n) : 0 ≤ bonus i j a b (patch i j t) := by
    unfold bonus reward
    split_ifs <;> norm_num
  by_cases same : row u = row v
  · have eq : exchange row u v = row := by funext x; unfold exchange; split_ifs <;> grind
    rw [eq, sub_self]
    exact add_nonneg (nn ..) (nn ..)
  rw [swap_formula _ rfl rfl same]
  have l := lead ne (row u) (row v) t
  have r := lead ne (row v) (row u) t
  unfold delta at l r ⊢
  by_cases a : u ∈ patch i j t <;> by_cases b : v ∈ patch i j t
  · simp only [bonus, a, b, ite_true, sub_self, mul_zero, zero_mul, one_mul]
    unfold reward
    split_ifs <;> norm_num
  · simpa [bonus, a, b] using l
  · simp only [bonus, a, b, ite_false, ite_true, Int.cast_sub] at *
    linarith
  · simp [bonus, a, b]

end BalancedExchange
