module

public import LateClique.LowPatterns
public import LateClique.CompareMass

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L}
variable {r J : ℕ} {z ρ α : ℝ} {x : Fin n} {c : Bool}
variable {δ η ε κ : ℝ}

open Filter

lemma eventual_linear (x : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, x ≤ ε*n :=
  ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hε).eventually_ge_atTop x

lemma choose_block (hκ : 0 < κ) :
    ∃ b : ℕ, 0 < b ∧ ((2*b+1:ℕ):ℝ) ≤ exp (κ*b) := by
  obtain ⟨b,hb,h₁⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (eventual_linear 6 (by positivity : 0 < κ^2))).exists
  refine ⟨b,hb,le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) 2)⟩
  norm_num [Nat.factorial]
  have h₂ : (1:ℝ) ≤ b := by exact_mod_cast hb
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (b:ℝ))]

lemma block_cost (hd : 1 ≤ d) (hn : b ≤ n) (hL : 2*L ≤ d*n) (hκ : 0 < κ)
    (hcost : ((2*b+1:ℕ):ℝ) ≤ exp (κ*b)) :
    ((2*b+1:ℕ):ℝ)^((L/b+1)*d) ≤ exp ((κ*(2*d*d))*n) := by
  refine (pow_le_pow_left₀ (by positivity) hcost _).trans ?_
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  have hh : b*(L/b+1) ≤ 2*d*n := by
    have h₁ := Nat.mul_div_le L b
    have h₂ : n ≤ d*n := Nat.le_mul_of_pos_left _ hd
    rw [mul_add,mul_one,show 2*d*n=d*n+d*n by ring]
    omega
  have h₁ := (Nat.cast_le (α:=ℝ)).mpr hh
  push_cast at h₁ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ κ*d)]

lemma profile_cost (hd : 1 ≤ d) (b L : ℕ) :
    ((2*b+1:ℕ):ℝ)^(L/b+1) ≤ ((2*b+1:ℕ):ℝ)^((L/b+1)*d) := by
  refine pow_le_pow_right₀ ?_ (Nat.le_mul_of_pos_right _ hd)
  exact_mod_cast (by omega : 1 ≤ 2*b+1)

lemma likelihood_cost (hd : 1 ≤ d) (hε : 0 < ε) (hL : 2*L ≤ d*n) :
    exp (ε/d*L) ≤ exp (ε*n) := by
  rw [Real.exp_le_exp,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (d:ℝ))]
  have hh : (L:ℝ) ≤ (d:ℝ)*n := by exact_mod_cast (show L ≤ d*n by omega)
  linarith only [mul_le_mul_of_nonneg_left hh hε.le]

lemma threshold_cost (hskip : d*n-2*L ≤ W)
    (hn : ((2:ℝ)^W)^2 ≤ ε*n) :
    ((2:ℝ)^(d*n-2*L))^2 ≤ exp (-4*ε*n)^6 * exp (48*ε*n) := by
  refine le_trans (pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^(d*n-2*L))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hskip) 2) ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add]
  refine hn.trans (le_trans ?_ (Real.add_one_le_exp _))
  push_cast
  nlinarith

lemma macro_cost {C A B : ℝ} (hn : 1 ≤ ε*n) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hC : C ≤ exp (ε*n)) (hA : A ≤ exp (ε*n)) (hB : B ≤ exp (ε*n)) :
    C * (A * exp (-4*ε*n) + B * exp (48*ε*n) * exp (-(100*ε)*n)) ≤ exp (-ε*n) := by
  have he : exp (ε*n) * (exp (ε*n)*exp (-4*ε*n) +
      exp (ε*n)*exp (48*ε*n)*exp (-(100*ε)*n)) ≤ exp (-ε*n) := by
    rw [mul_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,
      ← Real.exp_add,← Real.exp_add]
    have hh : 2 ≤ exp (ε*n) := by linarith [Real.add_one_le_exp (ε*n)]
    refine le_trans ?_ (show 2*exp (-2*ε*n) ≤ exp (-ε*n) from ?_)
    · rw [two_mul]
      exact add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))
    refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  refine le_trans ?_ he
  gcongr

end LateClique
