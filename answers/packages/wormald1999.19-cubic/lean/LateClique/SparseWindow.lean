module

public import LateClique.Alignment

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L}
variable {r J : ℕ} {z ρ α : ℝ} {x : Fin n} {c : Bool}

variable {η : ℝ}

lemma window_power (hρ : 1 ≤ ρ) (hn : 2*ρ ≤ n) (hi : i ≤ d*n) :
    exp (-2*ρ*d) ≤ (1-ρ/n)^i := by
  obtain ⟨hu,hv,hw⟩ := ratio_small hρ hn
  have hp : 0 < 1-ρ/n := by linarith
  have hn' : 0 < (n:ℝ) := by linarith
  have hh : -2*(ρ/n) ≤ log (1-ρ/n) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h
    have h₁ : (1-ρ/n)⁻¹ ≤ 1+2*(ρ/n) := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith
    linarith
  refine le_trans ?_ (pow_le_pow_of_le_one hp.le (by linarith) hi)
  rw [← Real.log_le_log_iff (by positivity) (pow_pos hp _),Real.log_exp,Real.log_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity))
  push_cast
  exact le_of_eq (by field_simp)

def MixingWindow (n L d b r J : ℕ) (ρ α η : ℝ) :=
  2 ≤ d ∧ 1 ≤ ρ ∧ 2*ρ ≤ n ∧ 0 < α ∧ 0 < η ∧
  r ≤ J ∧ J ≤ 2*L ∧ 2*L ≤ d*n ∧ plenty n L d b J ρ ∧
  4*(r:ℝ)*ρ ≤ exp (-2*ρ*d)*n ∧ α*n ≤ 2*r ∧
  (r:ℝ)+((2*L-J:ℕ):ℝ) ≤ η*n/2

lemma window_blue (hw : MixingWindow n L d b r J ρ α η)
    (hχ : η*n ≤ tally χ (2*L) false) :
    η/2 ≤ ((tally χ J false:ℝ)-tally χ r false)/n := by
  obtain ⟨_,hρ,hn,_,_,hr,hJ,_,_,_,_,hg⟩ := hw
  have hn' : 0 < (n:ℝ) := by linarith
  rw [le_div_iff₀ hn']
  have h₁ : tally χ r false ≤ r := by
    have := tally_total χ (hr.trans hJ)
    omega
  have h₂ := tally_change χ hJ le_rfl false
  rw [Nat.cast_sub hJ] at hg
  have h₃ := (Nat.cast_le (α:=ℝ)).mpr h₁
  have h₄ := (Nat.cast_le (α:=ℝ)).mpr h₂
  push_cast at hg h₄
  linarith

lemma sparse_power (hη : 0 < η) (hz : 0 < z)
    (hh : η/2*exp (-2*ρ*d) ≤ 1-z) (hred : α*n ≤ 4*(i:ℝ)) :
    ((1+z)/2)^i ≤ exp (-(η*exp (-2*ρ*d)*α/16)*n) := by
  have hp : (1+z)/2 ≤ exp ((z-1)/2) := by linarith [Real.add_one_le_exp ((z-1)/2)]
  refine (pow_le_pow_left₀ (by positivity) hp i).trans ?_
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (i:ℝ)),
    mul_le_mul_of_nonneg_left hred (by positivity : 0 ≤ η*exp (-2*ρ*d))]

lemma red_first (hw : MixingWindow n L d b r J ρ α η)
    (hχ : η*n ≤ tally χ (2*L) false) (hr : r ≤ 2*tally χ r true) :
    blockMean d b (2*L) (alignment (n:=n) χ (2*L)) ≤
      exp (-(η*exp (-2*ρ*d)*α/16)*n) := by
  have hb := window_blue hw hχ
  obtain ⟨hd,hρ,hn,_,hη,hrJ,hJ,hL,hA,hsmall,hα,_⟩ := hw
  have hn' : 0 < n := by exact_mod_cast (show 0 < (n:ℝ) by linarith)
  obtain ⟨z,hz,hzu,hgap,hs⟩ := backward_score hd hρ hn hA χ r hJ hrJ
  have hp := window_power hρ hn (show J-r ≤ d*n by omega)
  have hz' := (Real.exp_pos _).trans_le (hp.trans hz)
  have hgap' : η/2 * exp (-2*ρ*d) ≤ 1-z :=
    (mul_le_mul hb hp (Real.exp_pos _).le ((by positivity : (0:ℝ) ≤ η/2).trans hb)).trans hgap
  have hsmall' := hsmall.trans (mul_le_mul_of_nonneg_right (hp.trans hz)
    (by positivity : 0 ≤ (n:ℝ)))
  refine (alignment_bound hn' _ _ _ hJ le_rfl).trans (hs.trans
    ((initial_score hn' (by linarith) hA hrJ hsmall' hz' hzu χ le_rfl (hrJ.trans hJ)).trans
      (sparse_power hη hz' hgap' ?_)))
  have hh := (Nat.cast_le (α:=ℝ)).mpr hr
  push_cast at hh
  linarith

lemma sparse_bound (hw : MixingWindow n L d b r J ρ α η)
    (hχ : ∀ c, η*n ≤ tally χ (2*L) c) :
    blockMean d b (2*L) (alignment (n:=n) χ (2*L)) ≤
      exp (-(η*exp (-2*ρ*d)*α/16)*n) := by
  by_cases hr : r ≤ 2*tally χ r true
  · exact red_first hw (hχ false) hr
  have ht := tally_total χ (show r ≤ 2*L from hw.2.2.2.2.2.1.trans hw.2.2.2.2.2.2.1)
  have hh : r ≤ 2*tally (flipColors χ) r true := by simp; omega
  have h₁ := red_first hw (by simpa using hχ true) hh
  unfold alignment at h₁ ⊢
  simpa only [flip_consistent] using h₁

end LateClique
