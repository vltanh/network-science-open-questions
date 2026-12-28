module

public import HashimotoEdge.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace HashimotoEdge

/-- A reciprocal pair cannot lie strictly inside the edge circle. See `lem:strong`. -/
theorem strong (x y : ℂ) (q : ℝ) (hxy : x*y = (q:ℂ))
    (hq : 0 < q) (hx : ‖x‖ < Real.sqrt q) : Real.sqrt q < ‖y‖ := by
  have h : ‖x‖ * ‖y‖ = q := by
    rw [← norm_mul, hxy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  by_contra! hy
  have hl := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hx hy (norm_nonneg x)
    (Real.sqrt_pos.mpr hq)
  rw [Real.mul_self_sqrt hq.le, h] at hl
  exact lt_irrefl _ hl

/-- The compressed edge bound with fixed terminals. See `lem:positions`. -/
theorem positions (r h v e : ℕ) (hd : 3*v+h ≤ 2*e) (hr : e = r+v) :
    v+h ≤ 2*r ∧ e+h ≤ 3*r ∧ (e+h = 3*r ↔ 3*v+h = 2*e) := by
  omega

/-- Lengthening a chain used at least a times. See `lem:residual`. -/
theorem residual {ι : Type} (I : Finset ι) (c : ι → ℝ) (u : ℝ)
    (a l m : ℕ) (v : ι → ℕ) (hu : 0 < u) (hu' : u ≤ 1)
    (hm : m ≤ l) (hc : ∀ i ∈ I, 0 ≤ c i) (hv : ∀ i ∈ I, a ≤ v i) :
    (∑ i ∈ I, c i * u^(v i * l)) ≤
       u^(a * (l-m)) * ∑ i ∈ I, c i * u^(v i * m) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm, ← pow_add]
  apply mul_le_mul_of_nonneg_left _ (hc i hi)
  apply pow_le_pow_of_le_one hu.le hu'
  calc
    _ ≤ v i * (l-m) + v i * m := Nat.add_le_add_right (Nat.mul_le_mul_right _ (hv i hi)) _
    _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel hm]

/-- Pole budget and equality conditions. See `lem:budget`. -/
theorem budget (i r v e h g p : ℕ) (hr : r ≤ i)
    (hd : 3*v+h ≤ 2*e) (he : e = r+v) (hg : g ≤ e)
    (hp : p ≤ e-g + 2*(i-r)+1) :
    p+h+g ≤ 3*i+1 ∧
    (3*i+1 ≤ p → r = i ∧ v = 2*i ∧ h = 0 ∧ g = 0) ∧
    (1 ≤ h+g → 3*i ≤ p → r = i ∧ v+h = 2*i ∧ h+g = 1) := by
  obtain ⟨h₁,h₂,h₃⟩ := positions r h v e hd he
  omega

/-- Pairs of ports in a doubled trivalent tour. See `lem:ports`. -/
theorem portPairs (a b c : ℕ) (ha : a+b = 2) (hb : b+c = 2) (hc : c+a = 2) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  omega

/-- Vertex choices and edge residues for the extremal templates. See `lem:factors`. -/
theorem factors (D d q : ℝ) (i : ℕ) (hi : 1 ≤ i)
    (hD : 0 < D) (hd : 2 < d) (hq : 0 < q) :
    (D*d*q*(d-2))^(2*i)/(D*d*q)^(3*i) = scale D d q ^ i ∧
    (D*d*q*(d-2))^(2*i-1)*(d-2)/(D*d*q)^(3*i-1) = scale D d q ^ i ∧
    (D*d*q*(d-2))^(2*i-2)*(q*(d-2))/(D*d*q)^(3*i-2) = scale D d q ^ i * q/(d-2) := by
  have hx : 0 < d-2 := by linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  rw [show 2*j.succ - 1 = 2*j+1 by omega, show 3*j.succ - 1 = 3*j+2 by omega,
    show 2*j.succ - 2 = 2*j by omega, show 3*j.succ - 2 = 3*j+1 by omega]
  simp only [scale, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one,
    pow_add, pow_mul, div_pow, mul_pow]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    field_simp
    ring

/-- Counts of marks on a fixed tail and a loop insertion. See `lem:marked`. -/
theorem marked (i : ℕ) (N C : ℝ) (hi : 1 ≤ i) :
    (2*(N*(6*(i:ℝ)-3)/(12*i)) * ((6*(i:ℝ)-2)/(6*i-3))) =
      (3*(i:ℝ)-1)/(3*i)*N ∧
    (2 ≤ i → ((3*(i:ℝ)-1)/(3*i)) * (1/2) * (6*i/(6*i-6)) * 4 * (3*i-3) * C =
      2*(3*(i:ℝ)-1)*C) := by
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h : 0 < 6*(i:ℝ)-3 := by linarith
  constructor
  · field_simp
    ring
  intro h₂
  have hh : (2:ℝ) ≤ i := by exact_mod_cast h₂
  have hh' : 0 < 6*(i:ℝ)-6 := by linarith
  have hi₂ : 0 < (i:ℝ)-1 := by linarith
  field_simp
  ring

end HashimotoEdge
