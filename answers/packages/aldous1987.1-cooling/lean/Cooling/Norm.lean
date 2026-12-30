module

public import Cooling.Layers

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Cooling


variable {V : Type} [Fintype V]

variable {w : V → ℝ} {K : Kernel V} {a : ℝ}

lemma backwards (h : Expands w K a) (F : V → V → ℝ) :
    flux w K F = flux w K (fun i j => F j i) := by
  unfold flux
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.balance]

lemma discard (h : Expands w K a) (f : V → ℝ) (z : ∀ x, 0 ≤ f x) :
    flux w K (fun i _ => f i) ≤ mean w f := by
  apply sum_le_sum
  intro i _
  rw [← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (h.wt i) (h.rows i)) (z i)

private lemma scalar (a u v : ℝ) :
    2*(1+a)*(u*v) ≤ (2*a+a^2) * min (u^2) (v^2) + u^2 + v^2 := by
  rcases le_total (u^2) (v^2) with p|p
  · rw [min_eq_left p]
    nlinarith only [sq_nonneg ((1+a)*u-v)]
  rw [min_eq_right p]
  nlinarith only [sq_nonneg ((1+a)*v-u)]

private lemma estimate (h : Expands w K a) (f : V → ℝ) :
    form w K f f ≤ rate a * sq w f := by
  let d := fun x => (f x)^2
  have n : ∀ x, 0 ≤ d x := fun _ => sq_nonneg _
  have b := discard h d n
  have r : flux w K (fun _ j => d j) ≤ mean w d := by
    rw [backwards h]
    exact b
  have ha := h.lo
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1+a) by positivity)
  calc
    _ ≤ (2*a+a^2) * stay w K d + flux w K (fun i _ => d i) +
        flux w K (fun _ j => d j) := by
      simp only [form,stay,flux,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      change _ ≤ _ * (w i*K i j * min ((f i)^2) ((f j)^2)) +
        w i*K i j*(f i)^2 + w i*K i j*(f j)^2
      exact (show _ = w i*K i j * (2*(1+a)*(f i*f j)) by ring).trans_le
        ((mul_le_mul_of_nonneg_left (scalar a (f i) (f j))
          (mul_nonneg (h.wt i) (h.pos i j))).trans_eq (by ring))
    _ ≤ (2*a+a^2) * ((1-a)*mean w d) + mean w d + mean w d :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (layers h d n) (by positivity)) b) r
    _ = _ := by unfold rate sq; dsimp [d]; ring

/-- The cut estimate controls the absolute quadratic form without holding assumptions. See `lem:rayleigh`. -/
theorem rayleigh {V : Type} [Fintype V] {w : V → ℝ} {K : Kernel V} {a : ℝ}
    (h : Expands w K a) (f : V → ℝ) :
    |form w K f f| ≤ rate a * sq w f := by
  refine le_trans ?_ (show form w K (fun i => |f i|) (fun i => |f i|) ≤ rate a * sq w f from
    by simpa only [sq,sq_abs] using (estimate h (fun i => |f i|)))
  unfold form flux
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro x _
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro y _
  rw [abs_mul,abs_of_nonneg (mul_nonneg (h.wt x) (h.pos x y)),abs_mul]

private lemma mixed (h : Expands w K a) (f g : V → ℝ) :
    2 * form w K f g ≤ rate a * (sq w f + sq w g) := by
  have swap : form w K f g = form w K g f := by
    unfold form
    rw [backwards h]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have polar : form w K (fun x => f x + g x) (fun x => f x + g x) -
      form w K (fun x => f x - g x) (fun x => f x - g x) =
      2*form w K f g + 2*form w K g f := by
    simp only [form,flux,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [← swap] at polar
  have par : sq w (fun x => f x + g x) + sq w (fun x => f x - g x) =
      2*(sq w f + sq w g) := by
    simp only [sq,mean,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have l := (abs_le.mp (rayleigh h (fun x => f x + g x))).2
  have r := (abs_le.mp (rayleigh h (fun x => f x - g x))).1
  linarith only [l,r,polar,congrArg (fun x => rate a * x) par]

/-- A single step contracts squared norm by the square of the rate. See `thm:contraction`. -/
theorem contraction {V : Type} [Fintype V] {w : V → ℝ} {K : Kernel V} {a : ℝ}
    (h : Expands w K a) (f : V → ℝ) :
    sq w (act K f) ≤ (rate a)^2 * sq w f := by
  have g : 0 < rate a := by
    unfold rate
    nlinarith [h.lo,h.hi]
  have u := mixed h (act K f) (fun x => rate a * f x)
  have r : form w K (act K f) (fun x => rate a * f x) = rate a * sq w (act K f) := by
    unfold form flux sq mean
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only
    rw [pow_two,← mul_assoc,← mul_assoc]
    conv_rhs => rhs; unfold act
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have n : sq w (fun x => rate a * f x) = (rate a)^2 * sq w f := by
    simp only [sq,mean,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [r,n] at u
  apply le_of_mul_le_mul_left _ g
  linarith only [u]

end Cooling
