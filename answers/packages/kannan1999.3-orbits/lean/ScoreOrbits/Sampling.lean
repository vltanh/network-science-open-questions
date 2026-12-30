module

public import ScoreOrbits.Laws

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ScoreOrbits



/-- The bound on moved pair orbits pays for the proposal bits. See `lem:budget`. -/
theorem budget (n t m f b h c z : ℕ) (ht : t ≤ n) (hm : 2*m+n = n^2)
    (hf : 2*f+n+2*n*t = n^2+t^2+t) (hb : 3*b ≤ m + 2*f)
    (hk : 3*(h+c)+1 ≤ n+3*z) :
    (h+c)*t + b ≤ m+n*z := by
  have a := Nat.mul_le_mul_right t hk
  have d := Nat.mul_le_mul_right t ht
  have e := Nat.mul_le_mul_right z ht
  nlinarith

/-- Accepted marked outcomes have a common ticket probability. See `lem:cancel`. -/
theorem cancel (h c t m b : ℕ) (ha : (h+c)*t + b ≤ m) :
    ticket h c t m b = (1-1/(2:ℝ)^h) * (1/2)^m := by
  unfold ticket
  have hp : h*t + c*t + (m - (h+c)*t - b) + b = m := by
    rw [add_mul] at ha ⊢
    omega
  simp only [mul_assoc, ← pow_add, hp]

/-- Every orbit receives the same total ticket probability. See `thm:uniform`. -/
theorem uniform (G : Type) {X : Type} [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (x : X) (t b : G → ℕ) (h c m : ℕ)
    (ha : ∀ (y : MulAction.orbit G x) (g : MulAction.stabilizer G (y:X)),
      (h+c)*t g + b g ≤ m) :
    (∑ y : MulAction.orbit G x, ∑ g : MulAction.stabilizer G (y:X),
      ticket h c (t g) m (b g)) =
      Fintype.card G * ((1-1/(2:ℝ)^h) * (1/2)^m) := by
  let a := (1-1/(2:ℝ)^h) * (1/2)^m
  have count : ∀ y : MulAction.orbit G x,
      Fintype.card (MulAction.stabilizer G (y:X)) =
        Fintype.card (MulAction.stabilizer G x) := by
    intro y
    have hy := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G (y:X)
    have hx := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
    have eq : Fintype.card (MulAction.orbit G (y:X)) = Fintype.card (MulAction.orbit G x) :=
      Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => by
        rw [MulAction.orbit_eq_iff.mpr y.property]))
    rw [eq] at hy
    have pos : 0 < Fintype.card (MulAction.orbit G x) :=
      Fintype.card_pos_iff.mpr ⟨x, MulAction.mem_orbit_self x⟩
    exact Nat.eq_of_mul_eq_mul_left pos (hy.trans hx.symm)
  have key : ∀ y : MulAction.orbit G x,
      (∑ g : MulAction.stabilizer G (y:X), ticket h c (t g) m (b g)) =
      Fintype.card (MulAction.stabilizer G x) * a := by
    intro y
    calc
      _ = ∑ _g : MulAction.stabilizer G (y:X), a := by
        apply sum_congr rfl
        exact fun g _ => cancel _ _ _ _ _ (ha y g)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, count y]
  simp only [key, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul,
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group, a]

end ScoreOrbits
