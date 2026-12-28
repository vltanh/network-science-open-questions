module

public import CubicPrecision.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubicPrecision

private def Stable (r : Row) : Prop :=
  1/2 ≤ r.b ∧ r.b ≤ 2 ∧ r.b ≤ 2 * r.c ∧ r.c ≤ r.b

private def Large (j x : ℚ) : Prop := 0 < x → 1 ≤ 24*j^3*x

private theorem fifth {j b : ℚ} (hj : 6 ≤ j) (hb : 1/2 ≤ b) (hb' : b ≤ 2) :
    let v := if j = 6 then 0 else 1 / (2 * (j-2) * (j-4) * b)
    0 ≤ v ∧ v ≤ 1/8 ∧ (0 < v → 1 ≤ 4*j^2*v) := by
  dsimp only
  split
  · norm_num
  have hj2 : 4 ≤ j-2 := by linarith
  have hj4 : 2 ≤ j-4 := by linarith
  have hj0 : 0 < j := by linarith
  have b0 : 0 < b := by linarith
  have b2 : 0 < j-2 := by linarith
  have b4 : 0 < j-4 := by linarith
  let d := 2 * (j-2) * (j-4) * b
  have hd : 0 < d := by unfold d; positivity
  have hm : 8 ≤ d := by
    calc
      _ = 2 * 4 * 2 * (1 / 2 : ℚ) := by norm_num
      _ ≤ d := by unfold d; gcongr
  have hM : d ≤ 4*j^2 := by
    calc
      _ ≤ 2 * j * j * 2 := by unfold d; gcongr <;> linarith
      _ = _ := by ring
  refine ⟨(one_div_pos.mpr hd).le, one_div_le_one_div_of_le (by norm_num) hm, ?_⟩
  intro _
  change 1 ≤ 4*j^2 * (1/d)
  rw [← mul_div_assoc, le_div_iff₀ hd]
  simpa using hM

private theorem other {j v z : ℚ} (h : 0 < v → 1 ≤ 4*j^2*v)
    (hz' : z ≤ v)
    (hlo : 0 < z → v ≤ 6*j*z) : Large j z := by
  intro hpos
  have vpos := hpos.trans_le hz'
  linarith only [h vpos, mul_le_mul_of_nonneg_left (hlo hpos) (sq_nonneg j)]

private theorem third {j v : ℚ} {s : Row} (hj : 6 ≤ j) (hs : Stable s)
    (hv : 0 ≤ v) (h : 0 < v → 1 ≤ 4*j^2*v) :
    let z := v * (s.c / s.b) / (3 * (j-4))
    0 ≤ z ∧ z ≤ v ∧ Large j z := by
  rcases hs with ⟨h1, _, h2, h3⟩
  have hsb : 0 < s.b := by linarith
  have low : 1/2 ≤ s.c / s.b := (le_div_iff₀ hsb).2 (by linarith)
  have high : s.c / s.b ≤ 1 := (div_le_iff₀ hsb).2 (by linarith)
  have bp : 0 < 3*(j-4) := by linarith
  let z := v * (s.c / s.b) / (3 * (j-4))
  have hpos : 0 ≤ z := div_nonneg (mul_nonneg hv (by linarith)) bp.le
  have hmul : z * (3*(j-4)) = v * (s.c / s.b) := div_mul_cancel₀ _ bp.ne'
  have hm : z ≤ v := by
    linarith only [hmul, mul_le_mul_of_nonneg_left high hv,
      mul_le_mul_of_nonneg_left (show 1 ≤ 3*(j-4) by linarith) hpos]
  refine ⟨hpos, hm, other h hm ?_⟩
  intro _
  linarith only [hpos, hmul, mul_le_mul_of_nonneg_left low hv]

private theorem fourth {j v : ℚ} {s : Row} (hs : Stable s)
    (hv : 0 ≤ v) (h : 0 < v → 1 ≤ 4*j^2*v) :
    let t := if j < 10 then 0 else v / (2 * (j-6) * s.b)
    0 ≤ t ∧ t ≤ v ∧ Large j t := by
  dsimp only
  split
  · simp [Large, hv]
  next hj =>
    rcases hs with ⟨h1, h2, _, _⟩
    let m := 2 * (j-6) * s.b
    have hlo : 1 ≤ m := by
      unfold m
      linarith only [mul_le_mul (show 4 ≤ j-6 by linarith) h1 (by norm_num) (by linarith)]
    have hm : 0 < m := by linarith
    have hhi : m ≤ 6*j := by
      unfold m
      linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ j-6 by linarith)]
    have hpos : 0 ≤ v/m := div_nonneg hv hm.le
    have eq : v/m * m = v := div_mul_cancel₀ _ hm.ne'
    have ub : v/m ≤ v := by linarith only [eq, mul_le_mul_of_nonneg_left hlo hpos]
    exact ⟨hpos, ub, other h ub (fun _ => by
      linarith only [eq, mul_le_mul_of_nonneg_left hhi hpos])⟩

private theorem step {j : ℚ} {p s : Row} (hj : 6 ≤ j) (hp : Stable p) (hs : Stable s) :
    Stable (advance j p s) ∧ ∀ x y, (advance j p s).pair x y → Large j x := by
  rcases hp with ⟨hb, hb', _, _⟩
  let v := if j = 6 then 0 else 1 / (2 * (j-2) * (j-4) * p.b)
  let u := (3*j-8)/(4*(j-2))
  let w := 1/(j-2)
  let z := v * (s.c / s.b) / (3 * (j-4))
  let t := if j < 10 then 0 else v / (2 * (j-6) * s.b)
  have hj2 : 0 < j-2 := by linarith
  have h4 : 0 < 4*(j-2) := by linarith
  have hu : 1/2 ≤ u := (le_div_iff₀ h4).2 (by linarith)
  have hu' : u ≤ 3/4 := (div_le_iff₀ h4).2 (by linarith)
  have hw : 0 ≤ w := (one_div_pos.mpr hj2).le
  have hw' : w ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hw1 : w * (j-2) = 1 := div_mul_cancel₀ _ hj2.ne'
  obtain ⟨hv, hv', hv1⟩ : 0 ≤ v ∧ v ≤ 1/8 ∧ (0 < v → 1 ≤ 4*j^2*v) := fifth hj hb hb'
  obtain ⟨hz, hz', hz1⟩ : 0 ≤ z ∧ z ≤ v ∧ Large j z := third hj hs hv hv1
  obtain ⟨ht, ht', ht1⟩ : 0 ≤ t ∧ t ≤ v ∧ Large j t := fourth hs hv hv1
  have hj1 : 1 ≤ j := by linarith
  have hj3 : 1 ≤ j^3 := one_le_pow₀ hj1
  have big : ∀ {x : ℚ}, 1/2 ≤ x → Large j x := by
    intro x hx _
    linarith only [mul_le_mul hj3 hx (by norm_num) (by linarith)]
  have vw : Large j v := other hv1 le_rfl fun _ => by
    linarith only [mul_le_mul_of_nonneg_right hj hv, hv]
  have ww : Large j w := by
    intro _
    have sm : j ≤ j^3 := by simpa using pow_le_pow_right₀ hj1 (show 1 ≤ 3 by decide)
    linarith only [hw1, hw, mul_le_mul_of_nonneg_right sm hw]
  change Stable ⟨u,w,z,t,v⟩ ∧ ∀ x y, Row.pair ⟨u,w,z,t,v⟩ x y → Large j x
  constructor
  · simp only [Stable, Row.b, Row.c]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  intro x y pair
  simp only [Row.pair, Row.c] at pair
  rcases pair with ⟨_,rfl|rfl|rfl|rfl|rfl⟩|⟨_,rfl|rfl|rfl⟩
  exacts [big hu, ww, hz1, ht1, vw, big (by linarith), vw, ww]

private theorem invariant (i : ℕ) : Stable (rows i).1 ∧ Stable (rows i).2 ∧
    ∀ x y, (rows i).1.pair x y → Large (4 + 2*(i:ℚ)) x := by
  induction i with
  | zero =>
    simp only [rows]
    have h : Stable initial := by norm_num [initial, Stable, Row.b, Row.c]
    refine ⟨h,h,?_⟩
    intro x y hxy hx
    norm_num [initial, Row.pair, Row.b, Row.c] at hxy
    rcases hxy with ⟨_, h|h|h⟩|⟨_, h|h⟩ <;> subst x <;> norm_num at *
  | succ i ih =>
    have q := step (show 6 ≤ 6 + 2*(i:ℚ) by simp) ih.1 ih.2.1
    rw [rows]
    have he : (4 + 2*↑(i+1) : ℚ) = 6 + 2*↑i := by push_cast; ring
    rw [he]
    exact ⟨q.1,ih.1,q.2⟩

/-- Every positive B or C choice has probability at least 1/(48 j³), `lem:fraction`. -/
theorem fraction {i : ℕ} {x y : ℚ} (hp : (rows i).1.pair x y) (hx : 0 < x) :
    y ≤ 48 * (4 + 2*(i:ℚ))^3 * x := by
  have h := invariant i
  have hxy := h.2.2 x y hp hx
  have hy : y ≤ 2 := by
    rcases hp with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact h.1.2.2.2.trans h.1.2.1
    · exact h.1.2.1
  linarith

end CubicPrecision
