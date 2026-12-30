module

public import Quilt.Signs

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace Quilt


lemma charge_nonneg (a : Cell) : 0 ≤ charge a :=
  add_nonneg (mul_nonneg a.hp a.hg) (sq_nonneg _)

lemma area_lower (a : Cell) : a.g^2 + a.p^2 ≤ area a := by
  unfold area charge
  linarith [a.he, mul_nonneg a.hp a.hg, mul_le_mul_of_nonneg_right a.lo (sq_nonneg a.g)]

lemma area_positive (f : Fork) : 0 < area f.a := by
  linarith [area_lower f.a, sq_pos_of_pos f.ha, sq_nonneg f.a.p]

lemma debit_nonneg (f : Fork) : 0 ≤ debit f := by
  unfold debit
  linarith [f.ht, f.hz, sq_nonneg f.v, charge_nonneg f.a]

private lemma decay (g h : ℝ) (hg : 0 ≤ g) (hh : 8*h^2 ≤ 5*g^2) :
    h ≤ 4/5 * g := by
  nlinarith [sq_nonneg (h - 4/5*g)]

private lemma mixed (f : Fork) :
    f.b.p * f.b.g + f.c.p * f.c.g ≤
    4/5 * f.a.g * (f.a.p + 2*f.k) := by
  linarith only [mul_le_mul_of_nonneg_left (decay _ _ f.a.hg f.left) f.b.hp,
    mul_le_mul_of_nonneg_left (decay _ _ f.a.hg f.right) f.c.hp,
    mul_le_mul_of_nonneg_left f.load f.a.hg]

private lemma contactSquare (f : Fork) :
    f.b.p^2 + f.c.p^2 ≤ 9/10*f.a.p^2 + 1/10*f.a.p*f.a.g + 4*f.k*f.a.p + 4*f.k^2 := by
  rcases le_total f.a.p f.a.g with h|h
  · have hr := mul_le_mul_of_nonneg_right h f.a.hp
    have hl := f.load
    have hs := sq_le_sq₀ (add_nonneg f.b.hp f.c.hp)
      ((add_nonneg f.b.hp f.c.hp).trans hl)
    linarith only [hr, hs.mpr hl, mul_nonneg f.b.hp f.c.hp]
  · obtain ⟨h1,h2⟩ := f.split h
    have hn := f.b.hp.trans h1
    linarith only [mul_le_mul_of_nonneg_left f.load hn,
      mul_le_mul_of_nonneg_left h1 f.b.hp, mul_le_mul_of_nonneg_left h2 f.c.hp,
      sq_nonneg f.a.p, mul_nonneg f.hk f.a.hp, mul_nonneg f.a.hp f.a.hg]

/-- Control the total contact cost in the children. See `lem:ports`. -/
theorem portBound (f : Fork) :
    100 * (charge f.b + charge f.c) ≤ 97 * charge f.a + 10 * (f.t + f.z) := by
  unfold charge
  linarith only [contactSquare f, mixed f, sq_nonneg (f.a.p-40*f.k), sq_nonneg f.a.p,
    mul_nonneg f.a.hp f.a.hg, f.small, f.mixed, f.ht, f.hz]

private lemma totalBase (f : Fork) :
    f.b.d * f.b.g^2 + f.c.d * f.c.g^2 + f.v^2 + f.t ≤ f.a.d * f.a.g^2 := by
  rw [← f.debit, f.time]
  linarith only [mul_le_mul_of_nonneg_left f.mass (show 0 ≤ f.b.d by linarith [f.b.lo]),
    mul_le_mul_of_nonneg_right f.b.lo (sq_nonneg f.v)]

private lemma singleBase (f : Fork) (a : Cell) (ha : a.d = f.b.d)
    (hb : 8*a.g^2 ≤ 5*f.a.g^2) :
    a.d*a.g^2 + a.e + (f.t+f.z)/10 ≤ 98/100 * (f.a.d*f.a.g^2 + f.a.e) := by
  have hz : f.z ≤ f.a.e := by linarith [f.pay,f.b.he,f.c.he]
  rw [ha,f.time]
  linarith only [a.cap, hb, hz, f.a.he, mul_le_mul_of_nonneg_left hb
    (show 0 ≤ f.b.d by linarith [f.b.lo]), mul_le_mul_of_nonneg_right f.b.lo
    (sq_nonneg f.a.g), f.time, f.ht, sq_nonneg f.a.g]

/-- Pay for the split and contract each individual budget. See `lem:area`. -/
theorem areaBound (f : Fork) :
    area f.b + area f.c + 3/100 * debit f ≤ area f.a ∧
    area f.b ≤ 98/100 * area f.a ∧ area f.c ≤ 98/100 * area f.a := by
  have h := portBound f
  unfold area debit
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h, totalBase f, f.pay, sq_nonneg f.v, f.ht, f.hz]
  · linarith only [h, singleBase f f.b rfl f.left, charge_nonneg f.c, charge_nonneg f.a]
  · linarith only [h, singleBase f f.c f.debit.symm f.right,
      charge_nonneg f.b, charge_nonneg f.a]

/-- Compare the required margin with the split budget. See `lem:strip`. -/
theorem stripBound (f : Fork) :
    width f * (2*f.a.g + f.a.p) ≤ 20 * debit f ∧
    area f.a ≤ (2*f.a.g + f.a.p)^2 := by
  have hv : f.v * f.a.g ≤ 6*f.v^2 := by
    rcases f.heavy with h|h
    · simp [h]
    · linarith only [mul_le_mul_of_nonneg_left h f.hv]
  unfold area width debit charge
  constructor
  · linarith only [hv, f.small, f.mixed, f.ht, f.hz, sq_nonneg f.v,
      sq_nonneg (f.v - f.a.p), sq_nonneg (f.k - f.a.p),
      sq_nonneg f.a.p, mul_nonneg f.a.hp f.a.hg]
  · linarith only [f.a.cap, sq_nonneg f.a.g, mul_nonneg f.a.hp f.a.hg,
      mul_le_mul_of_nonneg_right f.a.hi (sq_nonneg f.a.g)]

end Quilt
