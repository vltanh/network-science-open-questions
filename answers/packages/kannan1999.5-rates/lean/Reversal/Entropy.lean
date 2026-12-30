module

public import Reversal.Forms

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Reversal


open scoped BigOperators

/-- A linear lower support for the directed logarithmic term on positive pairs. See `lem:tangent`. -/
theorem tangent (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    a*(Real.log u - Real.log v + 1) - (u/v)*b ≤ edge a b := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (u*b)/(a*v) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hu.ne' hb.ne',
    Real.log_mul ha.ne' hv.ne'] at h
  have e : a * (u*b/(a*v)-1) = u/v*b-a := by field_simp
  unfold edge
  linarith only [mul_le_mul_of_nonneg_left h ha.le,e]

/-- A positive function stays positive under the averaging operator. -/
theorem walk_pos {V I : Type} [Fintype I] [Nonempty I] (S : Frame V I)
    {f : V → ℝ} (hf : ∀ x, 0 < f x) (x : V) : 0 < walk S f x := by
  have hp : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hq := hf x
  have h : 0 < ∑ i, f (S.go x i) := sum_pos (fun i _ => hf _) univ_nonempty
  unfold walk
  positivity

/-- Clear the denominator of the half-lazy transition formula. -/
theorem walk_scale {V I : Type} [Fintype I] [Nonempty I] (S : Frame V I)
    (f : V → ℝ) (x : V) :
    (2*Fintype.card I : ℝ) * walk S f x = ∑ i, (f x + f (S.go x i)) := by
  have hp : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [walk,mul_div_cancel₀ _ (by positivity),sum_add_distrib]
  simp

/-- McShine's edge coupling controls the directed entropy terms after a lazy step. See `lem:coupling`. -/
theorem localStep {V I : Type} [Fintype I] [Nonempty I] (S : Frame V I)
    (f : V → ℝ) (hf : ∀ x, 0 < f x) (x : V) (i : I) :
    (2*Fintype.card I : ℝ) * around S (walk S f) x i ≤
    ∑ j, if j = i then 0 else
      around S f x i + around S f (S.go x j) (S.turn x j i) := by
  let y := S.go x i
  let u := walk S f x
  let v := walk S f y
  have hu : 0 < u := walk_pos S hf x
  have hv : 0 < v := walk_pos S hf y
  let a := Real.log u - Real.log v + 1
  let b := u/v
  have bound (j : I) :
      (f x+f (S.go x j))*a-b*(f y+f (S.go y (S.turn x i j))) ≤
      if j = i then 0 else around S f x i + around S f (S.go x j) (S.turn x j i) := by
    split
    · next eq =>
      subst j
      have e : S.go y (S.turn x i i) = x := S.back x i
      rw [e]
      change (f x+f y)*a-b*(f y+f x) ≤ 0
      have hx := tangent _ _ _ _ (hf x) (hf x) hu hv
      have hy := tangent _ _ _ _ (hf y) (hf y) hu hv
      simp only [edge,sub_self,mul_zero] at hx hy
      dsimp [a,b]
      linarith
    · next ne =>
      have e : S.go y (S.turn x i j) = S.go (S.go x j) (S.turn x j i) :=
        S.square x i j (Ne.symm ne)
      rw [e,add_mul,mul_add b]
      exact (by
        rw [show ∀ a b c d : ℝ, a+b-(c+d) = (a-c)+(b-d) from by intros;ring]
        exact add_le_add (tangent _ _ _ _ (hf x) (hf y) hu hv)
          (tangent _ _ _ _ (hf (S.go x j)) (hf _) hu hv))
  have h := sum_le_sum (s := univ) (fun j _ => bound j)
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, ← walk_scale S f x,
    (S.turn x i).sum_comp (fun k => f y + f (S.go y k)), ← walk_scale S f y] at h
  refine le_trans (le_of_eq ?_) h
  change (2*Fintype.card I : ℝ)*edge u v = (2*Fintype.card I : ℝ)*u*a -
    b*((2*Fintype.card I : ℝ)*v)
  unfold edge a b
  field_simp
  ring

end Reversal
