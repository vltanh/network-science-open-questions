module

public import IsomerDelay.Graph

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

variable [Fintype V] {u t : ℕ}

/-- A positive total at least N times t, or any positive total for t = 1, supplies a heavy slot. -/
theorem heavy (f : V → ℕ) (h : 0 < ∑ i, f i)
    (cap : t = 1 ∨ Fintype.card V * t ≤ ∑ i, f i) :
    ∃ i, t ≤ f i := by
  by_contra! bad
  have ne : (univ : Finset V).Nonempty := by
    by_contra! empty
    simp [empty] at h
  have lt : ∑ i, f i < ∑ _i : V, t :=
    sum_lt_sum_of_nonempty ne (fun i _ => bad i)
  simp only [sum_const, card_univ, Nat.nsmul_eq_mul] at lt
  rcases cap with rfl | cap
  · have hz : ∀ i, f i = 0 := fun i => by have := bad i; omega
    simp [hz] at h
  · omega

theorem heavy_pair (h : 0 < mass X)
    (cap : t = 1 ∨ Fintype.card V ^ 2 * t ≤ mass X) :
    ∃ i j, t ≤ X i j := by
  by_cases one : t = 1
  · subst t
    exact exists_pair h
  have bound := cap.resolve_left one
  rw [sq, mul_assoc] at bound
  obtain ⟨i, le⟩ := heavy (degree X) h (.inr bound)
  have nt : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  by_cases z : t = 0
  · exact ⟨i, i, z ▸ Nat.zero_le _⟩
  have pos := (Nat.mul_pos nt (Nat.pos_of_ne_zero z)).trans_le le
  exact ⟨i, heavy (X i) pos (.inr le)⟩

variable [DecidableEq V]

private def outside (X : Graph V) (c : V) : Graph V :=
  fun i j => if i = c ∨ j = c then 0 else X i j

private theorem outside_mass (v : Valid X) (c : V) :
    mass X = mass (outside X c) + degree X c + degree X c := by
  have eq (i j : V) : X i j =
      outside X c i j + (if i = c then X c j else 0) + (if j = c then X c i else 0) := by
    by_cases a : i = c <;> by_cases b : j = c <;> simp [outside, a, b, v.diag, v.symm]
  calc
    _ = ∑ i, ∑ j, (outside X c i j + (if i = c then X c j else 0)
                      + (if j = c then X c i else 0)) := by
        exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => eq i j))
    _ = _ := by simp [sum_add_distrib, sum_ite_irrel, mass, degree]

/-- A positive directed count off a vertex yields a heavy outside pair. -/
theorem off_pair (v : Valid X) (ht : 0 < t) (hp : 2 * degree X c < mass X)
    (limit : t = 1 ∨ 2 * degree X c + Fintype.card V ^ 2 * t ≤ mass X) :
    ∃ i j, i ≠ c ∧ j ≠ c ∧ t ≤ X i j := by
  rw [outside_mass v c] at hp limit
  obtain ⟨i, j, p⟩ := heavy_pair (X := outside X c) (t := t) (by omega) (by omega)
  unfold outside at p
  split at p
  · omega
  rename_i hn
  exact ⟨i, j, (not_or.mp hn).1, (not_or.mp hn).2, p⟩

theorem off_degree (w : Valid Y) (deg : degree X = degree Y)
    (ac : a ≠ c) (bc : b ≠ c) : 2 * degree X c + Y a b ≤ mass X := by
  have m : mass X = mass Y := by simp [mass, deg]
  have h1 : outside Y c a b ≤ degree (outside Y c) a :=
    single_le_sum (f := outside Y c a) (by simp) (mem_univ b)
  have h2 : degree (outside Y c) a ≤ mass (outside Y c) :=
    single_le_sum (f := degree (outside Y c)) (by simp) (mem_univ a)
  have le : Y a b ≤ mass (outside Y c) := by simpa [outside, ac, bc] using h1.trans h2
  rw [deg, m, outside_mass w c]
  omega

end IsomerDelay
