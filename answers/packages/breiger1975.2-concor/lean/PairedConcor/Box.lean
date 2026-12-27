module

public import PairedConcor.Pearson

@[expose] public section
open Finset Filter Topology
open scoped Matrix
noncomputable section

namespace PairedConcor

variable {I : Type} [Fintype I] {R : Matrix I I ℝ}

private lemma interpolate {x y d r : ℝ} (hr : 0 ≤ r)
    (hx : d ≤ x) (hx' : x ≤ 1) (hy : d ≤ y) (hy' : y ≤ 1) :
    (2*d - r*(1+d^2)) * ((1-d)^2 - (x-d)*(y-d) - (1-x)*(1-y)) +
      2*(1-r)*d^2 * ((1-x)*(1-y)) + 2*(1-r) * ((x-d)*(y-d)) ≤
    (1-d)^2 * (2*x*y-r*(x^2+y^2)) := by
  have hn := add_nonneg
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'))
    (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy'))
  linarith only [mul_nonneg (mul_nonneg hr (sq_nonneg (1-d))) hn]

private lemma aggregate {P T W z n q r B L H : ℝ}
    (hp : 0 ≤ P) (ht₀ : 0 ≤ T) (hw : 0 ≤ W) (hz : 0 ≤ z) (hn : 0 ≤ n)
    (hu : r ≤ 1) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (hbl : (1-r)*q^2/4 ≤ B+L) (hh : (1-r)*q^2 ≤ H)
    (ht : W+P+T=n*q^2) (hz₁ : z ≤ P+T) (hz₂ : z ≤ W+2*P) :
    (1-r)*z^2 ≤ 2*n*(B*W+L*T+H*P) := by
  have hs : z ≤ n*q^2 := by linarith
  have ha : z ≤ n*q^2/2 + P := by linarith
  have hz' : z^2 ≤ n*q^2*(z/2+P) := by
    linarith only [mul_le_mul_of_nonneg_right ha hz, mul_le_mul_of_nonneg_right hs hp]
  have hc : (1-r)*q^2*(z/4+P/2) ≤ B*W+L*T+H*P := by
    let u := max 0 (z-2*P)
    have hu₀ : 0 ≤ u := le_max_left _ _
    have hu₁ : u ≤ W := max_le hw (by linarith)
    have hu₂ : u ≤ T := max_le ht₀ (by linarith)
    have hu₃ : z-2*P ≤ u := le_max_right _ _
    have hn' := mul_le_mul_of_nonneg_left hu₃
      (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg q))
    linarith only [mul_le_mul_of_nonneg_right hbl hu₀, mul_le_mul_of_nonneg_right hh hp,
      mul_le_mul_of_nonneg_left hu₂ hl, mul_le_mul_of_nonneg_left hu₁ hb, hn']
  linarith only [mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hc hn]

private lemma signed_sum {s x y : I → ℝ} (hs : Signs s) (h : ∀ i, |x i| ≤ y i) :
    |∑ i, s i * x i| ≤ ∑ i, y i := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hi : |s i| = 1 := by nlinarith [sq_abs (s i), hs i, abs_nonneg (s i)]
  rw [abs_mul, hi, one_mul]
  exact h i

private lemma box_totals {s x y : I → ℝ} (hs : Signs s) (hb : ∑ i, s i = 0)
    {d r : ℝ} (hd : 0 ≤ d) (hr : d ≤ r) (hu : r ≤ 1)
    (h₁ : r*(1+d^2) ≤ 2*d) (h₂ : r*(11*d^2+2*d+3) ≤ 7*d^2+10*d-1)
    (hx : ∀ i, d ≤ x i ∧ x i ≤ 1) (hy : ∀ i, d ≤ y i ∧ y i ≤ 1) :
    (1-r) * ((1-d) * ((∑ i, s i * x i) + ∑ i, s i * y i))^2 ≤
      2*(Fintype.card I : ℝ)*(1-d)^2 * ∑ i, (2*x i*y i - r*(x i^2+y i^2)) := by
  let p := fun i => (x i-d)*(y i-d)
  let t := fun i => (1-x i)*(1-y i)
  let w := fun i => (1-d)^2 - p i - t i
  let B := 2*d-r*(1+d^2)
  let L := 2*(1-r)*d^2
  let H := 2*(1-r)
  let q := 1-d
  let z := |q * ((∑ i, s i*x i) + ∑ i, s i*y i)|
  have hp : ∀ i, 0 ≤ p i := fun i =>
    mul_nonneg (sub_nonneg.mpr (hx i).1) (sub_nonneg.mpr (hy i).1)
  have ht : ∀ i, 0 ≤ t i := fun i =>
    mul_nonneg (sub_nonneg.mpr (hx i).2) (sub_nonneg.mpr (hy i).2)
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    dsimp [w,p,t]
    linarith only [mul_nonneg (sub_nonneg.mpr (hx i).1) (sub_nonneg.mpr (hy i).2),
      mul_nonneg (sub_nonneg.mpr (hy i).1) (sub_nonneg.mpr (hx i).2)]
  have he : ∑ i, s i * (p i - t i) =
      q * ((∑ i, s i*x i) + ∑ i, s i*y i) := by
    calc
      _ = q * ((∑ i, s i*x i) + (∑ i, s i*y i) - (1+d)*∑ i, s i) := by
        simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by dsimp [q,p,t]; ring
      _ = _ := by rw [hb]; ring
  have ha : z ≤ (∑ i, p i) + ∑ i, t i := by
    unfold z
    rw [← he, ← sum_add_distrib]
    exact signed_sum hs fun i => by
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hp i), abs_of_nonneg (ht i)])
  have hb' : z ≤ (∑ i, w i) + 2*(∑ i, p i) := by
    have hu' : ∑ i, s i * (w i + 2*p i) = ∑ i, s i * (p i - t i) := by
      calc
        _ = (∑ i, s i * (p i - t i)) + q^2 * ∑ i, s i := by
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by dsimp [q,w]; ring
        _ = _ := by rw [hb]; ring
    unfold z
    rw [← he, ← hu', mul_sum, ← sum_add_distrib]
    exact signed_sum hs fun i =>
      (abs_of_nonneg (add_nonneg (hw i) (mul_nonneg (by norm_num) (hp i)))).le
  have he' : (∑ i, w i) + (∑ i, p i) + (∑ i, t i) = (Fintype.card I : ℝ)*q^2 := by
    simp only [w, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, q]
    ring
  have hbL : (1-r)*q^2/4 ≤ B+L := by dsimp [B,L,q]; linarith
  have hh : (1-r)*q^2 ≤ H := by
    have hq : q^2 ≤ 2 := by dsimp [q]; nlinarith [hr.trans hu]
    exact (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hu)).trans_eq (mul_comm _ _)
  have hL : 0 ≤ L :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu)) (sq_nonneg _)
  have agg := aggregate (sum_nonneg fun i _ => hp i) (sum_nonneg fun i _ => ht i)
    (sum_nonneg fun i _ => hw i)
    (show 0 ≤ z from abs_nonneg _) (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
    hu (sub_nonneg.mpr h₁) hL hbL hh he' ha hb'
  have he'' : B*(∑ i, w i) + L*(∑ i, t i) + H*(∑ i, p i) ≤
      q^2 * ∑ i, (2*x i*y i - r*(x i^2+y i^2)) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ =>
      interpolate (hd.trans hr) (hx i).1 (hx i).2 (hy i).1 (hy i).2
  dsimp only [z,q] at agg
  rw [sq_abs] at agg
  rw [mul_assoc (2 * _)]
  exact agg.trans (mul_le_mul_of_nonneg_left he'' (by positivity))

/-- Inner product after removing the component parallel to a sign vector. -/
def projected (s x y : I → ℝ) :=
  (∑ i, x i*y i) - (∑ i, s i*x i)*(∑ i, s i*y i)/(Fintype.card I : ℝ)

/-- A dimension-free angular estimate for a projected box. See `lem:box`. -/
theorem box_bound [Nonempty I] {s x y : I → ℝ} (hs : Signs s) (hb : ∑ i, s i = 0)
    {d r : ℝ} (hd : 0 ≤ d) (hd' : d < 1) (hr : d ≤ r) (hu : r ≤ 1)
    (h₁ : r*(1+d^2) ≤ 2*d) (h₂ : r*(11*d^2+2*d+3) ≤ 7*d^2+10*d-1)
    (hx : ∀ i, d ≤ x i ∧ x i ≤ 1) (hy : ∀ i, d ≤ y i ∧ y i ≤ 1) :
    r * (projected s x x + projected s y y) ≤ 2 * projected s x y := by
  let n : ℝ := Fintype.card I
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let A := ∑ i, s i*x i
  let D := ∑ i, s i*y i
  have hq := box_totals hs hb hd hr hu h₁ h₂ hx hy
  have he : (1-r)*(A+D)^2 ≤
      2*n*∑ i, (2*x i*y i - r*(x i^2+y i^2)) := by
    apply le_of_mul_le_mul_left _ (pow_pos (sub_pos.mpr hd') 2)
    dsimp only [A,D,n]
    linarith only [hq]
  have hv : 2*(2*A*D-r*(A^2+D^2)) ≤ (1-r)*(A+D)^2 := by
    linarith only [mul_nonneg (add_nonneg zero_le_one (hd.trans hr)) (sq_nonneg (A-D))]
  have hh : ∑ i, (2*x i*y i - r*(x i^2+y i^2)) =
      2*(∑ i, x i*y i) - r*((∑ i, x i*x i) + ∑ i, y i*y i) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hh] at he
  change r*(((∑ i, x i*x i)-A*A/n)+((∑ i, y i*y i)-D*D/n)) ≤
    2*((∑ i, x i*y i)-A*D/n)
  field_simp
  simp only [sq]
  linarith only [he,hv]

lemma cross_center [Nonempty I] (R : Matrix I I ℝ) (i j : I) :
    cross (center R) i j = cross R i j -
      (∑ k, R k i) * (∑ k, R k j) / (Fintype.card I : ℝ) := by
  have hn : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [cross, center, Matrix.of_apply, sub_mul, mul_sub, sum_sub_distrib,
    ← sum_mul, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- The entries of a column with both signs incorporated. -/
def aligned (s : I → ℝ) (R : Matrix I I ℝ) (i k : I) := s k*s i*R k i

lemma aligned_sum {s : I → ℝ} (hs : Signs s) (R : Matrix I I ℝ) (i : I) :
    ∑ k, s k * aligned s R i k = s i * ∑ k, R k i := by
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  dsimp [aligned]
  linear_combination s i * R k i * hs k

lemma aligned_cross [Nonempty I] {s : I → ℝ} (hs : Signs s) (R : Matrix I I ℝ) (i j : I) :
    projected s (aligned s R i) (aligned s R j) = s i*s j*cross (center R) i j := by
  have he : ∑ k, aligned s R i k * aligned s R j k = s i*s j*cross R i j := by
    rw [cross, mul_sum]
    apply sum_congr rfl
    intro k _
    dsimp [aligned]
    linear_combination (s i*s j*R k i*R k j) * hs k
  rw [projected, he, aligned_sum hs, aligned_sum hs, cross_center]
  ring

lemma aligned_mass [Nonempty I] {s : I → ℝ} (hs : Signs s) (R : Matrix I I ℝ) (i : I) :
    projected s (aligned s R i) (aligned s R i) = mass (center R) i := by
  rw [aligned_cross hs, ← sq, hs i, one_mul, mass]

lemma valid_of_signed [Nonempty I] {s : I → ℝ} (hb : ∑ i, s i = 0)
    {d : ℝ} (hd : 0 < d) (hl : ∀ i j, d ≤ s i * s j * R i j) : Valid R := by
  intro i
  rw [mass_eq]
  by_contra! hz
  have he : ∀ k, R k i = (∑ l, R l i) / Fintype.card I := by
    intro k
    have hu := (single_le_sum (f := fun j => center R j i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ k)).trans hz
    exact sub_eq_zero.mp (show center R k i = 0 by nlinarith)
  have hp : 0 < ∑ k, s k*s i*R k i :=
    sum_pos (fun k _ => hd.trans_le (hl k i)) univ_nonempty
  have hu : ∑ k, s k*s i*R k i = (∑ k, s k)*s i*((∑ l, R l i) / Fintype.card I) := by
    rw [sum_mul, sum_mul]
    exact sum_congr rfl fun k _ => by rw [he k]
  rw [hu, hb, zero_mul, zero_mul] at hp
  exact lt_irrefl _ hp

end PairedConcor
