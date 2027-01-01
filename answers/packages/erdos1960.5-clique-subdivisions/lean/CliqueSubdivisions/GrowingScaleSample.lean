module

public import CliqueSubdivisions.GrowingScaleLocal

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.GrowingPivot.Bracket

open Pivot Forest Bare

namespace ScaleGrid

variable {n : ℕ} {x z η ξ R : ℝ}

structure Site (n : ℕ) (x η R : ℝ) : Prop where
  band : Band n x
  epos : 0 < η
  small : η ≤ 1/1000
  tiny : x ≤ η/8
  large : 1 ≤ R
  cost : R^2 ≤ (n:ℝ)
  cheap : x ≤ 1/R^2
  tol : 2*R/scale n x ≤ η
  remote : 131072 ≤ (n:ℝ)*x^3/Real.log n

def Sampled (n : ℕ) (x η : ℝ) (π : Ordering n) : Prop :=
  ∃ k : ℕ, |stepZ n k-x| ≤ η*x ∧ AtScale x (32*η) (reveal π k)

def κ := 36*Real.exp 3 + 2*(momentCap*12+momentCap*12) + 1024

lemma κ_pos : 0 < κ := by
  have h := Forest.cap_pos
  unfold κ
  positivity

lemma Site.window (h : Site n x η R) {k : ℕ} (hk : |(k:ℝ)-Bare.center n x| < margin n x) :
    |stepZ n k - x| ≤ η*x := by
  have b := h.band
  have hn := b.count'
  have hx := b.pos
  have hη := h.epos
  obtain ⟨hl,hu⟩ := Growth.probAt_bounds b.count hx (by linarith only [b.small])
  have ho := prob_two b.count b.center
  have hi : 0 ≤ n * probAt n x := by
    rw [prob_at b.count hx]
    have := parameter_pos hx
    positivity
  have hs : stepSize n x ≤ η*x := by
    apply (div_le_iff₀ b.scale_pos).mpr
    have he := (div_le_iff₀ b.scale_pos).mp h.tol
    linarith only [mul_le_mul_of_nonneg_right he hx.le,
      mul_le_mul_of_nonneg_right h.large hx.le,hx]
  have hw := mul_le_mul_of_nonneg_left hs hn.le
  have ht := mul_le_mul_of_nonneg_left h.tiny (mul_pos hn hx).le
  have hl' := mul_le_mul_of_nonneg_left hl hn.le
  rw [mul_sub,mul_div_cancel₀ _ hn.ne'] at hl'
  have hu' := mul_le_mul_of_nonneg_left hu hn.le
  unfold Bare.center margin at hk
  rw [Nat.cast_choose_two] at hk
  obtain ⟨hk₁,hk₂⟩ := abs_lt.mp hk
  rw [abs_le,stepZ]
  constructor
  · apply le_of_mul_le_mul_left _ hn
    rw [mul_sub,← mul_assoc,mul_comm (n:ℝ) 2,mul_assoc,mul_sub,mul_div_cancel₀ _ hn.ne']
    linarith only [hk₁,hl',ho,b.step_wide,hw]
  · apply le_of_mul_le_mul_left _ hn
    rw [mul_sub,← mul_assoc,mul_comm (n:ℝ) 2,mul_assoc,mul_sub,mul_div_cancel₀ _ hn.ne']
    linarith only [hk₂,hu',hi,ht,hw,b.step_wide]

lemma Site.tail (h : Site n x η R) :
    prob (independent (probAt n x))
      (fun S : EdgeSet n => ¬ nearProfile (coreSize S) (coreSurplus S) n x (2*R/scale n x)) + 1024*x
      ≤ κ / R^2 := by
  have b := h.band
  have hn := b.count'
  have hx := b.pos
  have hR : 0 < R := by linarith only [h.large]
  have hg : 1 ≤ (n:ℝ)*x^3 := by
    have he := pow_le_pow_left₀ (by norm_num) b.large 2
    rw [scale,Real.sq_sqrt (by positivity)] at he
    linarith only [he]
  have he := finite_error b.count b.center (div_pos (parameter_pos hx) hn)
    (mul_div_cancel₀ _ hn.ne').symm hg hR (h.tol.trans (by linarith only [h.small]))
  rw [← prob_at b.count hx] at he
  have hh := (remote_error_le (show 1 < n from b.two) h.remote).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) h.cost)
  have he' : Real.exp (-R) ≤ 2/R^2 := by
    have hp := Real.pow_div_factorial_le_exp R hR.le 2
    norm_num [Nat.factorial] at hp
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    field_simp
    linarith only [hp]
  have hm : 0 ≤ momentCap*12+momentCap*12 := by
    have := Forest.cap_pos
    positivity
  refine (add_le_add (he.trans (add_le_add hh (mul_le_mul_of_nonneg_right he' hm)))
    (mul_le_mul_of_nonneg_left h.cheap (show (0:ℝ) ≤ 1024 by norm_num))).trans ?_
  unfold κ
  exact le_of_eq (by ring)

lemma Site.error (h : Site n x η R) :
    prob uniformOrder (fun π : Ordering n => ¬ Sampled n x η π) ≤ κ/R^2 := by
  let B : EdgeSet n → Prop := fun S =>
    ¬ nearProfile (coreSize S) (coreSurplus S) n x (2*R/scale n x)
  have hh := mixture_le (prob_nonnegative n x)
    (fun S => margin n x ≤ |(S.card:ℝ)-Bare.center n x|)
    (fun _ => prob uniformOrder (fun π : Ordering n => ¬ Sampled n x η π))
    (fun S => prob uniformOrder (fun π => B (reveal π S.card)))
    (fun _ => prob_one uniform_nonneg (uniform_sum _) _)
    (fun _ => prob_nonneg uniform_nonneg _) (fun S hs => by
      refine prob_mono uniform_nonneg ?_
      intro π hf hg
      exact hf ⟨S.card,h.window (lt_of_not_ge hs),near_scale h.band.center h.tiny h.small h.tol hg⟩)
  rw [← sum_mul,independent_sum,one_mul,← random_prefix] at hh
  exact (hh.trans (add_le_add le_rfl (size_error h.band h.band.center))).trans h.tail

end ScaleGrid

end CliqueSubdivisions.GrowingPivot.Bracket
