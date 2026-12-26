module

public import SphereContributions.Support

/-! Scaling and three-dimensional stability of the distance test. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {n : ℕ} {H : Graph n} {r h : ℝ}

@[simp] theorem coord_smul (x : Positions n) (r : ℝ) (v : Vertex n) (k : Fin 3) :
    coord (r • x) v k = r * coord x v k := by
  cases v using Fin.cases <;> simp [smul_eq_mul]

theorem region_scale (H : Graph n) (hr : 0 < r) :
    region H r = r • region H 1 := by
  have hm (x : Positions n) : r • x ∈ region H r ↔ x ∈ region H 1 := by
    change (∀ e ∈ H, ∑ k, delta (r • x) e k ^ 2 < r ^ 2) ↔
      ∀ e ∈ H, ∑ k, delta x e k ^ 2 < (1 : ℝ) ^ 2
    simp only [delta, coord_smul, ← mul_sub, mul_pow, ← mul_sum, one_pow]
    apply forall_congr'
    intro e
    apply forall_congr'
    intro _
    conv_lhs => rhs; rw [← mul_one (r ^ 2)]
    exact mul_lt_mul_iff_right₀ (by positivity)
  ext x
  rw [Set.mem_smul_set]
  constructor
  · intro hx
    exact ⟨r⁻¹ • x, (hm _).mp (by simpa [hr.ne'] using hx), smul_inv_smul₀ hr.ne' _⟩
  · rintro ⟨x,hx,rfl⟩
    exact (hm _).mpr hx

/-- Scaling the cutoff scales the pinned volume in dimension 3n. -/
theorem scale_integral (H : Graph n) (hr : 0 < r) :
    volume.real (region H r) = r^(3*n) * integral H := by
  have dim : Module.finrank ℝ (Positions n) = 3*n := by
    rw [Module.finrank_pi]
    simp [Coordinate, Nat.mul_comm]
  rw [region_scale H hr, Measure.real, Measure.addHaar_smul_of_nonneg _ hr.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), dim]
  rfl

private theorem ball_step (f g : Fin 3 → ℝ) (hr : 0 < r) (hh : 0 ≤ h)
    (hf : ∑ k, f k ^ 2 < r^2) (hg : ∀ k, |g k - f k| ≤ h) :
    ∑ k, g k ^ 2 < (r+2*h)^2 := by
  let b (k : Fin 3) := g k - f k
  have hb : ∑ k, b k ^ 2 ≤ (2*h)^2 := by
    calc
      _ ≤ ∑ _ : Fin 3, h^2 := sum_le_sum fun i _ => by
        dsimp [b]
        nlinarith [hg i, abs_nonneg (g i - f i), sq_abs (g i - f i)]
      _ ≤ _ := by simp; nlinarith
  have hs : ∑ k, f k * b k ≤ r * (2*h) := by
    have hsq := (sum_mul_sq_le_sq_mul_sq univ f b).trans
      (mul_le_mul hf.le hb (sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _))
    have hpos : 0 ≤ r*(2*h) := by positivity
    rw [← mul_pow] at hsq
    nlinarith
  have ht : ∀ i, g i ^ 2 = f i ^ 2 + 2 * (f i * b i) + b i ^ 2 := by
    intro i
    dsimp [b]
    ring
  simp only [ht, sum_add_distrib, ← mul_sum]
  nlinarith

theorem tile_iff (hp : 0 < h) (q : Lattice n) (x : Positions n) :
    x ∈ tile h q ↔ index h x = q := by
  simp only [tile, Set.mem_pi, Set.mem_univ, Set.mem_Ico, forall_const, funext_iff, index,
    Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp, point]
  simp [mul_comm h, add_mul]

theorem coord_tile {x : Positions n} {q : Lattice n} (hp : 0 < h) (hx : x ∈ tile h q)
    (v : Vertex n) (k : Fin 3) :
    coord (point h q) v k ≤ coord x v k ∧ coord x v k < coord (point h q) v k + h := by
  cases v using Fin.cases with
  | zero => simp [hp]
  | succ j =>
    simp only [coord_vertex]
    exact Set.mem_pi.mp hx (j,k) (Set.mem_univ _)

theorem delta_tile {x : Positions n} {q : Lattice n} (hp : 0 < h) (hx : x ∈ tile h q)
    (e : Edge n) (k : Fin 3) : |delta x e k - delta (point h q) e k| ≤ h := by
  have b := coord_tile hp hx e.1 k
  have c := coord_tile hp hx e.2 k
  rw [abs_le, delta, delta]
  constructor <;> linarith

theorem tile_upper {x : Positions n} {q : Lattice n} (hp : 0 < h)
    (hx : x ∈ tile h q) (hq : point h q ∈ region H 1) : x ∈ region H (1+2*h) := by
  intro e he
  exact ball_step _ _ zero_lt_one hp.le (hq e he) (delta_tile hp hx e)

theorem tile_lower {x : Positions n} {q : Lattice n} (hp : 0 < h)
    (hs : 2*h < 1) (hx : x ∈ tile h q) (hd : x ∈ region H (1-2*h)) :
    point h q ∈ region H 1 := by
  intro e he
  have h' := ball_step (delta x e) (delta (point h q) e) (sub_pos.mpr hs) hp.le (hd e he)
    (fun k => by rw [abs_sub_comm]; exact delta_tile hp hx e k)
  rwa [sub_add_cancel] at h'

end

end SphereContributions
