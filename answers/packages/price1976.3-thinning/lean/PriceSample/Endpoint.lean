module

public import PriceSample.Turn

@[expose] public section
open Set Function Topology Filter
open scoped Classical
noncomputable section

namespace PriceSample


variable {d j M : ℕ} {p c : ℝ} {x : ℕ → ℝ}

private lemma finite_raw (d : ℕ) (p : ℝ) (x : ℕ → ℝ)
    (j k : ℕ) (h : M = j+k) :
    raw d p (cut M x) j = ∑ i ∈ Finset.range k, weight (1-p) (j+d) i * x (j+i) := by
  unfold raw
  rw [tsum_eq_sum (s:=Finset.range k) (fun i hi => by
    rw [Finset.mem_range] at hi
    rw [cut, ite_eq_right (by omega), mul_zero])]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [cut, ite_eq_left (by omega)]

private lemma choose_two (n : ℕ) :
    (((n+2).choose 2 : ℕ):ℝ) = (n+2)*(n+1)/2 := by
  have h := Nat.add_one_mul_choose_eq (n+1) 1
  rw [Nat.choose_one_right] at h
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  exact_mod_cast h.symm

lemma rows (d j : ℕ) (p : ℝ) (x : ℕ → ℝ) :
    let y := raw d p (cut (j+3) x)
    let a : ℝ := j+2+d
    y (j+2) = x (j+2) ∧
    y (j+1) = x (j+1) + a*(1-p)*x (j+2) ∧
    y j = x j + (a-1)*(1-p)*x (j+1) + a*(a-1)/2*(1-p)^2*x (j+2) := by
  dsimp only
  rw [finite_raw d p x (j+2) 1 rfl, finite_raw d p x (j+1) 2 rfl,
    finite_raw d p x j 3 rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, weight,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.add_zero, Nat.cast_one, pow_zero,
    pow_one, zero_add, one_mul, choose_two]
  push_cast
  constructor
  · trivial
  constructor <;> ring

lemma cell_ratio (d : ℕ) (hp : 0 < p) (x : ℕ → ℝ) (j : ℕ) :
    sample d p x j / sample d p x (j+1) =
      raw d p x j / (p * raw d p x (j+1)) := by
  rw [sample, sample, show j+1+d = j+d+1 by omega, pow_succ, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ hp.ne')]

private lemma cap {r a X Y Z : ℝ}
    (hr : 1 < r) (ha : r ≤ a) (hp : 0 < p) (hu : p ≤ 1)
    (hc : 0 < c) (hY : 0 < Y) (hZ : 0 < Z)
    (e : r*Y = (r+c+r*a*(1-p))*Z)
    (f : (r-1)*X = (r-1+c+(r-1)*(a-1)*(1-p))*(Y-a*(1-p)*Z)
      + (r-1)*a*(a-1)/2*(1-p)^2*Z) :
    let S := Y / (p*Z)
    let h := (1-p)/p
    let F := (r+a)*S + a*(r*S-1)
    let Q := a*(r+1)*(a+1)
    0 < S ∧ r*(S-1) = c+(c+r*(a+1))*h ∧
      S*(r*(S-1)-(r-1)*(X/(p*Y)-1)) = F*h - Q*h^2/2 ∧ Q*h < F := by
  intro S h F Q
  have hs : 0 < S := div_pos hY (mul_pos hp hZ)
  have ht : r*(S-1) = c+(c+r*(a+1))*h := by
    dsimp [S,h]
    field_simp
    linear_combination e
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hu) hp.le
  refine ⟨hs, ht, ?_, ?_⟩
  · have t : r*S*p = r+c+r*a*(1-p) := by
      apply mul_right_cancel₀ hZ.ne'
      dsimp [S]
      field_simp
      rw [e, mul_comm _ Z]
    have t' : r-1+c+(r-1)*(a-1)*(1-p) = p*(r*S-1) - (r+a)*(1-p) := by
      linear_combination -t
    rw [t'] at f
    dsimp [F,Q,S,h] at *
    field_simp at f ⊢
    linear_combination -f
  · have h1 : (a+1)*h < S-1 := by
      apply (mul_lt_mul_iff_right₀ (by linarith : 0 < r)).mp
      linarith only [ht, hc, mul_nonneg hc.le hh]
    have h2 : Q*h < a*(r+1)*(S-1) := by
      dsimp [Q]
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left h1 (by have : 0 < a := by linarith
                                          positivity)
    apply h2.trans
    dsimp [F]
    linarith only [mul_pos (show 0 < r by linarith) hs,
      mul_pos (show 0 < r by linarith) (show 0 < a by linarith)]

/-- The last ratios obey a quadratic on an interval of strict monotonicity. See `thm:terminal`. -/
theorem terminal (d : ℕ) {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hc : 0 < c) (hx : Profile c x) (j : ℕ) :
    let y := sample d p (cut (j+3) x)
    let r : ℝ := j+2
    let a := r+d
    let S := y (j+1) / y (j+2)
    let h := (1-p)/p
    let F := (2*r+d)*S + a*(r*S-1)
    let Q := a*(r+1)*(a+1)
    0 < S ∧ fit y (j+1) = c + (c + r*(a+1))*h ∧
      S*(fit y (j+1) - fit y j) = F*h - Q*h^2/2 ∧ Q*h < F := by
  let f := cut (j+3) x
  let r : ℝ := j+2
  let a := r+d
  let X := raw d p f j
  let Y := raw d p f (j+1)
  let Z := raw d p f (j+2)
  obtain ⟨z,y,w⟩ := rows d j p x
  have hZ : 0 < Z := by unfold Z f; rw [z]; exact (hx (j+2)).1
  have hY : 0 < Y := by
    unfold Y f
    rw [y]
    exact add_pos_of_pos_of_nonneg (hx _).1
      (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hp')) (hx _).1.le)
  have e : r*Y = (r+c+r*a*(1-p))*Z := by
    unfold Y Z f
    rw [z,y]
    have h := (hx (j+1)).2
    push_cast at h
    dsimp [a,r]
    linear_combination -h
  have t : (r-1)*X = (r-1+c+(r-1)*(a-1)*(1-p))*(Y-a*(1-p)*Z)
      + (r-1)*a*(a-1)/2*(1-p)^2*Z := by
    unfold X Y Z f
    rw [z,y,w]
    dsimp [a,r]
    linear_combination -(hx j).2
  have hr : 1 < r := by unfold r; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have ha : r ≤ a := le_add_of_nonneg_right (Nat.cast_nonneg d)
  have bound := cap hr ha hp hp' hc hY hZ e t
  dsimp only [fit]
  rw [cell_ratio d hp _ (j+1), cell_ratio d hp _ j, Nat.cast_add, Nat.cast_one,
    show (j:ℝ)+1+1 = r by unfold r; ring, show (j:ℝ)+1 = r-1 by unfold r; ring,
    show 2*r+d = r+a by unfold a; ring]
  exact bound

end PriceSample
