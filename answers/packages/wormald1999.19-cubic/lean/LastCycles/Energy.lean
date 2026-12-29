module

public import LastCycles.SquareError

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A V : Type} [Fintype A] [Fintype V]
  {d n k M i t : ℕ} {x h S : ℝ}
  {E H : Finset (A × A)} {q : A → ℕ} {f : A ↪ V} {G J : Graph V}
  {a b : A} {u v : V} {e : A × A} {R : Profile A}
variable {m η c C : ℝ}
variable {j : ℕ}

lemma square_drift_scalar {a b z L : ℝ} (ha : |a| ≤ 1) (hh : 0 < h)
    (hb : b^2 ≤ L) (he : |z-a-h*(b-a)| ≤ C*h^2) :
    9*h^2 + (2*a*z - a^2) ≤ a^2 + h*(L + (9+2*C)*h) := by
  have hx : a*(z-a-h*(b-a)) ≤ C*h^2 :=
    (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_of_le_one_left
      (abs_nonneg _) ha).trans he)
  have h₁ : 2*a*(b-a) ≤ L := by nlinarith [sq_nonneg (a-b)]
  linarith [mul_le_mul_of_nonneg_left h₁ hh.le]

lemma square_drift (s : Bulk d i m G) (hj : j ≤ d) (hx : 0 ≤ x) :
    mean d G (fun J => discrepancy j J (x+stepSize d G)^2) ≤
      discrepancy j G x ^ 2 + stepSize d G * (energy d G x +
        (9 + 2*(6+m*d))*stepSize d G) := by
  let a := discrepancy j G x
  let p := fun J : Graph V => discrepancy j J (x+stepSize d G)
  have h (u v) (hp : (u,v) ∈ options d univ G) :
      p (link G u v) ^ 2 ≤ 9*stepSize d G ^ 2 + (2*a*p (link G u v) - a^2) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (discrepancy_change s hp hx j) 2
    rw [sq_abs] at hh
    unfold p a
    linarith
  refine (mean_le (p:=fun J => p J ^ 2)
    (g:=fun J => 9*stepSize d G ^ 2 + (2*a*p J-a^2)) h).trans ?_
  rw [mean_plus _ _ (fun _ => 9*stepSize d G ^ 2)
      (fun J => 2*a*p J - a^2),mean_const s.toStage,
    mean_sub _ _ (fun J => 2*a*p J) (fun _ => a^2),mean_const s.toStage,mean_scale _ _ _ p]
  exact square_drift_scalar (discrepancy_bound hx j G) s.step
    (energy_self ((Nat.sub_le _ 1).trans hj) G x) (discrepancy_drift s hj hx)

lemma energy_drift (s : Bulk d i m G) (hx : 0 ≤ x) :
    mean d G (fun J => energy d J (x+stepSize d G)) ≤
      energy d G x + stepSize d G * (((d:ℝ)+1) *
        (energy d G x + (9+2*(6+m*d))*stepSize d G)) := by
  rw [show (fun J => energy d J (x+stepSize d G)) =
      (fun J => ∑ j ∈ range (d+1), discrepancy j J (x+stepSize d G)^2) from rfl,
    mean_sum _ _ _ (fun j J => discrepancy j J (x+stepSize d G)^2)]
  refine (sum_le_sum fun j hj => square_drift s (Nat.le_of_lt_succ (mem_range.mp hj)) hx).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]
  unfold energy
  exact le_of_eq (by ring)

lemma energy_next (s : Bulk d i m G) (hp : (u,v) ∈ options d univ G)
    (hx : 0 ≤ x) :
    energy d (link G u v) (x+stepSize d G) ≤
      2 * energy d G x + 18 * ((d:ℝ)+1) * stepSize d G ^ 2 := by
  have h (j) (_ : j ∈ range (d+1)) : discrepancy j (link G u v) (x+stepSize d G)^2 ≤
      2 * discrepancy j G x ^ 2 + 18*stepSize d G^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (discrepancy_change s hp hx j) 2
    rw [sq_abs] at hh
    linarith [sq_nonneg (discrepancy j (link G u v) (x+stepSize d G) - 2 * discrepancy j G x)]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_succ,← mul_sum]
  unfold energy
  exact le_of_eq (by ring)

def weight (d : ℕ) (η : ℝ) (G : Graph V) (x : ℝ) :=
  η + η⁻¹ * energy d G x

lemma weight_le (hη : 0 < η) (d : ℕ) (G : Graph V) (x : ℝ) :
    η ≤ weight d η G x :=
  le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hη.le) (energy_nonneg d G x))

lemma weight_discrepancy (hη : 0 < η) (d : ℕ) (G : Graph V) (x : ℝ) :
    |discrepancy d G x| ≤ weight d η G x := by
  have he := energy_self (le_refl d) G x
  rw [weight,← div_eq_inv_mul,← sub_le_iff_le_add',le_div_iff₀ hη]
  nlinarith [sq_nonneg (|discrepancy d G x| - η),sq_abs (discrepancy d G x)]

lemma normalize_weight {Z X : ℝ} (hη : 0 < η) (hh : h ≤ η^2)
    (hz : 0 ≤ Z) (hC : 1 ≤ C) (hx : X ≤ Z + C*h) :
    η⁻¹ * X ≤ C * (η + η⁻¹ * Z) := by
  rw [← div_eq_inv_mul,← div_eq_inv_mul,div_le_iff₀ hη,mul_assoc,add_mul,
    div_mul_cancel₀ _ hη.ne']
  linarith [mul_le_mul_of_nonneg_left hh (zero_le_one.trans hC),
    le_mul_of_one_le_left hz hC]

def weightGrowth (d : ℕ) (m : ℝ) := ((d:ℝ)+1)*(9+2*(6+m*d))

lemma weight_drift (s : Bulk d i m G) (hx : 0 ≤ x) (hη : 0 < η)
    (hs : stepSize d G ≤ η^2) :
    mean d G (fun J => weight d η J (x+stepSize d G)) ≤
      (1+weightGrowth d m * stepSize d G)*weight d η G x := by
  have hm := s.posM
  have ht := s.step
  have hc : 1 ≤ 9+2*(6+m*d) := by linarith [show 0 ≤ m*(d:ℝ) by positivity]
  have he := normalize_weight hη hs (energy_nonneg d G x) hc (le_refl _)
  unfold weight weightGrowth
  rw [mean_plus _ _ (fun _ => η) (fun J => η⁻¹ * energy d J (x+stepSize d G)),
    mean_const s.toStage,mean_scale _ _ _ (fun J => energy d J _)]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (energy_drift s hx)
    (inv_pos.mpr hη).le)).trans ?_
  linarith [mul_le_mul_of_nonneg_left he
    (show 0 ≤ ((d:ℝ)+1)*stepSize d G by positivity)]

def weightCap (d : ℕ) := 2+18*((d:ℝ)+1)

lemma weight_next (s : Bulk d i m G) (hp : (u,v) ∈ options d univ G)
    (hx : 0 ≤ x) (hη : 0 < η) (hs : stepSize d G ≤ η) :
    weight d η (link G u v) (x+stepSize d G) ≤ weightCap d * weight d η G x := by
  have hh := pow_le_pow_left₀ s.step.le hs 2
  have he := energy_next s hp hx
  have hz := energy_nonneg d G x
  unfold weight weightCap
  rw [← div_eq_inv_mul,← div_eq_inv_mul,← le_sub_iff_add_le',div_le_iff₀ hη,sub_mul,
    mul_assoc _ (_ + _) η,add_mul η,div_mul_cancel₀ _ hη.ne']
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 18*((d:ℝ)+1) by positivity),
    mul_nonneg (show 0 ≤ 18*((d:ℝ)+1) by positivity) hz,sq_nonneg η]

end LastCycles
