module

public import IsomerDelay.Volume

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

variable [DecidableEq V] {t : ℕ}

theorem copies (v : Valid X) (ht : 0 < t) (hp : t ≤ X a b) : t • edge a b ≤ X := by
  have ne := v.ne (ht.trans_le hp)
  intro i j
  change t * edge a b i j ≤ X i j
  unfold edge
  split
  · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
    simpa [ne] using hp
  split
  · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
    simpa only [zero_add, mul_one, v.symm i j] using hp
  simp

theorem afford_two (h : t • edge a b ≤ X) (g : t • edge c d ≤ X)
    (ac : a ≠ c) (ad : a ≠ d) : t • (edge a b + edge c d) ≤ X := by
  intro i j
  simp only [Pi.smul_apply, Pi.add_apply]
  by_cases ha : i = a ∨ j = a
  · have ez : edge c d i j = 0 := by
      rcases ha with rfl | rfl <;> simp [edge, ac, ad]
    rw [ez, add_zero]
    exact h i j
  have ea := not_or.mp ha
  have ez : edge a b i j = 0 := by simp [edge, ea.1, ea.2]
  rw [ez, zero_add]
  exact g i j

theorem afford_three {u : V} (h : t • (edge a u + edge b u) ≤ X)
    (g : t • edge c d ≤ X) (cu : c ≠ u) (du : d ≠ u) :
    t • (edge a u + edge b u + edge c d) ≤ X := by
  intro i j
  simp only [Pi.smul_apply, Pi.add_apply]
  by_cases ha : i = u ∨ j = u
  · have ez : edge c d i j = 0 := by
      rcases ha with rfl | rfl <;> simp [edge, Ne.symm cu, Ne.symm du]
    rw [ez, add_zero]
    exact h i j
  have ea := not_or.mp ha
  have ez (x) : edge x u i j = 0 := by simp [edge, ea.1, ea.2]
  rw [ez, ez, zero_add, zero_add]
  exact g i j

variable [Fintype V]

omit [DecidableEq V] in
theorem row_supply (v : Valid X)
    (low : X a b < t) (ht : 0 < t) (hp : 0 < degree X a)
    (lim : t = 1 ∨ Fintype.card V ^ 2 * t ≤ degree X a) :
    ∃ i, a ≠ i ∧ b ≠ i ∧ t ≤ X a i := by
  have nc : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  have sqle : Fintype.card V ≤ Fintype.card V ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ nc
  obtain ⟨i, hi⟩ := heavy (X a) hp
    (lim.imp_right fun h => (Nat.mul_le_mul_right t sqle).trans h)
  exact ⟨i, v.ne (ht.trans_le hi), fun eq => by subst i; omega, hi⟩

/-- A bounded edit realizes the prescribed decrease at a fixed pair. -/
theorem decrease (v : Valid X) (ne : a ≠ b) (ht : 0 < t) {u : ℕ} (hu : 0 < u)
    (pa : u ≤ degree X a) (pb : u ≤ degree X b)
    (off : ∀ z, a ≠ z → b ≠ z → 2 * degree X z + u ≤ mass X)
    (lim : t = 1 ∨ Fintype.card V ^ 2 * t ≤ u) :
    ∃ R S, Valid R ∧ Valid S ∧ mass R ≤ 6 ∧ mass S ≤ 4 ∧
      t • R ≤ X ∧ degree R = degree (S + edge a b) := by
  by_cases yes : t ≤ X a b
  · exact ⟨edge a b, 0, edge_ok ne, Valid.zero, by simp, by simp, copies v ht yes, by simp⟩
  obtain ⟨i, ai, bi, ia⟩ := row_supply v (lt_of_not_ge yes) ht
    (hu.trans_le pa) (lim.imp_right (·.trans pa))
  obtain ⟨j, bj, aj, jb⟩ := row_supply v (a := b) (b := a)
    (by rw [v.symm]; omega) ht (hu.trans_le pb) (lim.imp_right (·.trans pb))
  have both := afford_two (copies v ht ia) (copies v ht jb) ne aj
  have vok := (edge_ok ai).add (edge_ok bj)
  by_cases e : i = j
  · subst j
    have bound := off i ai bi
    obtain ⟨c, d, ci, di, cd⟩ := off_pair v ht (c := i) (by omega) (by omega)
    refine ⟨edge a i + edge b i + edge c d, edge c i + edge d i,
      vok.add (edge_ok (v.ne (ht.trans_le cd))), (edge_ok ci).add (edge_ok di),
      by simp, by simp, afford_three both (copies v ht cd) ci di, ?_⟩
    funext z
    simp only [degree_add, edge_degree]
    ac_rfl
  · refine ⟨edge a i + edge b j, edge i j, vok, edge_ok e, by simp, by simp, both, ?_⟩
    funext z
    simp only [degree_add, edge_degree]
    ac_rfl

theorem reduce (v : Valid X) (w : Valid Y) (deg : degree X = degree Y)
    (ht : 0 < t) (hp : 0 < Y a b)
    (lim : t = 1 ∨ Fintype.card V ^ 2 * t ≤ Y a b) :
    ∃ R S, Valid R ∧ Valid S ∧ mass R ≤ 6 ∧ mass S ≤ 4 ∧
      t • R ≤ X ∧ degree R = degree (S + edge a b) := by
  apply decrease v (w.ne hp) ht hp _ _ (fun _ => off_degree w deg) lim
  · rw [deg]
    exact single_le_sum (f := Y a) (by simp) (mem_univ b)
  · rw [deg, w.symm a b]
    exact single_le_sum (f := Y b) (by simp) (mem_univ a)

end IsomerDelay
