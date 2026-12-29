module

public import CubicOrbits.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubicOrbits



/-- The fixed pairs over any single orbit have total mass equal to group order. See `lem:mass`. -/
theorem mass (G X : Type) [Group G] [MulAction G X] [Fintype G]
    [∀ y : X, Fintype (MulAction.stabilizer G y)]
    (x : X) [Fintype (MulAction.orbit G x)] :
    (∑ y : MulAction.orbit G x, Fintype.card (MulAction.stabilizer G (y : X))) =
      Fintype.card G := by
  have hs (y : MulAction.orbit G x) :
      Fintype.card (MulAction.stabilizer G (y : X)) =
      Fintype.card (MulAction.stabilizer G x) := by
    exact Fintype.card_congr
      (MulAction.stabilizerEquivStabilizerOfOrbitRel
        (show MulAction.orbitRel G X (y : X) x from y.property)).toEquiv
  simp_rw [hs]
  rw [sum_const, card_univ, smul_eq_mul]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x

/-- Uniform fixed pairs assign equal probability to every orbit. See `thm:law`. -/
theorem orbitLaw (G X : Type) [Group G] [MulAction G X] [Fintype G]
    [∀ y : X, Fintype (MulAction.stabilizer G y)]
    (x : X) [Fintype (MulAction.orbit G x)] (q : ℕ) (hq : 0 < q) :
    (∑ y : MulAction.orbit G x, (Fintype.card (MulAction.stabilizer G (y : X)) : ℚ) /
      (q * (Fintype.card G : ℚ))) = 1 / (q : ℚ) := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, mass G X x]
  have hg : 0 < (Fintype.card G : ℚ) := by exact_mod_cast Fintype.card_pos
  field_simp

/-- Only the indicated ratios can support an orbit across unequal lengths. See `lem:ratios`. -/
theorem ratios (k l g x y : ℕ)
    (hk : k = g*y) (hl : l = g*x) (h : l < k)
    (hx : 0 < x) (hy : y ≤ 3) :
    (x = 1 ∧ y = 2 ∧ k = 2*l) ∨ (x = 1 ∧ y = 3 ∧ k = 3*l) ∨
      (x = 2 ∧ y = 3 ∧ 2*k = 3*l) := by
  have hxy : x < y := by
    by_contra! hh
    have := Nat.mul_le_mul_left g hh
    omega
  have hh : (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3) := by omega
  rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- The cubic capacity permits only one demand costing at least two. See `lem:one`. -/
theorem oneTarget (s : Finset ℕ) (c : ℕ → ℕ)
    (h : ∀ i ∈ s, 2 ≤ c i) (hcap : ∑ i ∈ s, c i ≤ 3) :
    s.card ≤ 1 := by
  have hb : ∑ _ ∈ s, 2 ≤ ∑ i ∈ s, c i := sum_le_sum h
  rw [sum_const, smul_eq_mul] at hb
  omega

private theorem split (i j : ℕ) :
    (i+j).choose i * i.factorial * j.factorial = (i+j).factorial := by
  simpa only [Nat.add_sub_cancel_left] using
    Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)

/-- Block placements give an integral factorial quotient. See `lem:positions`. -/
theorem positions (a b v z : ℕ) :
    placement a b v z * a.factorial * b.factorial * z.factorial =
      (a + (b + (v + z))).factorial := by
  unfold placement
  rw [← split a (b+(v+z)), ← split b (v+z), ← split v z]
  ring

/-- The normalized pending factorials contribute one binomial. See `lem:merge`. -/
theorem merge (a b v z p j u : ℕ) :
    placement a b v z * (v+p).choose v * a.factorial * b.factorial *
      z.factorial * p.factorial * j.factorial * u.factorial * v.factorial =
    (a + (b + (v + z))).factorial * (v+p).factorial * j.factorial * u.factorial := by
  rw [← positions a b v z, ← split v p]
  ring

/-- A frontier of ratio three uses at most two exponents of two per column. See `lem:column`. -/
theorem twoPerColumn (q k a b : ℕ) (ha : k ≤ 3*(q*2^a))
    (hb : q*2^b ≤ k) (hq : 0 < q) : b ≤ a+1 := by
  by_contra! h
  have hh : q * 2^(a+2) ≤ q * 2^b :=
    Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_add, ← Nat.mul_assoc] at hh
  have hp : 0 < q * 2^a := by positivity
  omega

end CubicOrbits
