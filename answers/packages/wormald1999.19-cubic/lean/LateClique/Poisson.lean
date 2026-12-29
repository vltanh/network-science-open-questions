module

public import LateClique.ExposureDefs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique


def trunc (r : ℕ) (x : ℝ) := ∑ i ∈ range r, x^i / i.factorial

lemma poisson_eq (r : ℕ) (x : ℝ) : poisson r x = exp (-x) * trunc r x := rfl

lemma trunc_step (r : ℕ) (x : ℝ) :
    trunc (r+1) x = trunc r x + x^r/r.factorial := sum_range_succ _ _

lemma trunc_deriv (r : ℕ) (x : ℝ) :
    HasDerivAt (trunc r) (trunc (r-1) x) x := by
  induction r with
  | zero =>
    rw [show trunc 0 = fun _ => 0 by ext; simp [trunc]]
    exact hasDerivAt_const x (0:ℝ)
  | succ r ih =>
    have h := ih.add ((hasDerivAt_pow r x).div_const r.factorial)
    have he : trunc (r-1) x + (r:ℝ)*x^(r-1)/r.factorial = trunc r x := by
      cases r with
      | zero => simp
      | succ r =>
        rw [Nat.succ_sub_one,trunc_step,Nat.factorial_succ]
        push_cast
        field_simp
    rw [he] at h
    simpa only [Pi.add_def,Nat.succ_sub_one,show trunc (r+1) =
      fun x => trunc r x + x^r/r.factorial from funext (trunc_step r)] using h

lemma poisson_deriv (r : ℕ) (x : ℝ) :
    HasDerivAt (poisson r) (poisson (r-1) x - poisson r x) x := by
  have h := (hasDerivAt_id' x).neg.exp.mul (trunc_deriv r x)
  convert! h using 1
  simp only [poisson_eq,Pi.neg_apply]
  ring

lemma monotone_lower {a b : ℝ} (f g : ℝ → ℝ) (hab : a ≤ b)
    (h : ∀ x, a ≤ x → HasDerivAt f (g x) x ∧ 0 ≤ g x) : f a ≤ f b := by
  have hm : MonotoneOn f (Set.Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (h x hx).1.continuousAt.continuousWithinAt
    · exact fun x hx => (h x (interior_subset hx)).1.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨hd,hn⟩ := h x (interior_subset hx)
    rw [hd.deriv]
    exact hn
  exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hab) hab

variable {x y h : ℝ}

lemma poisson_nonneg (r : ℕ) (hx : 0 ≤ x) : 0 ≤ poisson r x :=
  mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => by positivity)

lemma poisson_le (r : ℕ) (hx : 0 ≤ x) : poisson r x ≤ 1 := by
  rw [poisson,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos x),mul_one]
  exact Real.sum_le_exp_of_nonneg hx r

@[simp] lemma poisson_zero (x : ℝ) : poisson 0 x = 0 := by simp [poisson]

lemma poisson_mono (r : ℕ) (hx : 0 ≤ x) : poisson (r-1) x ≤ poisson r x := by
  cases r with
  | zero => exact le_rfl
  | succ r =>
    rw [Nat.succ_sub_one,poisson_eq,poisson_eq,trunc_step]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le

lemma poisson_antitone (r : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) : poisson r y ≤ poisson r x := by
  have h := monotone_lower (fun t => -poisson r t) (fun t => -(poisson (r-1) t-poisson r t))
    hxy (fun t ht => ⟨(poisson_deriv r t).neg,by linarith [poisson_mono r (hx.trans ht)]⟩)
  exact neg_le_neg_iff.mp h

lemma trunc_mono (r : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) : trunc r x ≤ trunc r y :=
  sum_le_sum fun _ _ => by gcongr

lemma poisson_lower_step (r : ℕ) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    exp (-h) * (poisson r x + h * poisson (r-1) x) ≤ poisson r (x+h) := by
  let f (t : ℝ) := trunc r t - t * trunc (r-1) x
  have hd (t : ℝ) : HasDerivAt f (trunc (r-1) t - trunc (r-1) x) t := by
    convert! (trunc_deriv r t).sub ((hasDerivAt_id' t).mul_const (trunc (r-1) x)) using 1
    ring
  have hc := monotone_lower f (fun t => trunc (r-1) t - trunc (r-1) x)
    (le_add_of_nonneg_right hh : x ≤ x+h)
    (fun t ht => ⟨hd t,sub_nonneg.mpr (trunc_mono _ hx ht)⟩)
  have hl : trunc r x + h*trunc (r-1) x ≤ trunc r (x+h) := by unfold f at hc; linarith
  simp only [poisson_eq,neg_add,Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ exp (-x)*exp (-h))]

lemma poisson_upper_step (r : ℕ) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    poisson r (x+h) ≤ poisson r x -
      (1-exp (-h)) * (poisson r x-poisson (r-1) x) := by
  let f (t : ℝ) := exp t * (poisson (r-1) x - poisson r (x+t))
  have hd (t : ℝ) : HasDerivAt f (exp t * (poisson (r-1) x - poisson (r-1) (x+t))) t := by
    have h := (poisson_deriv r (x+t)).comp t ((hasDerivAt_id' t).const_add x)
    convert! (Real.hasDerivAt_exp t).mul (h.const_sub (poisson (r-1) x)) using 1
    simp only [Function.comp_apply]
    ring
  have hm := monotone_lower f (fun t => exp t * (poisson (r-1) x - poisson (r-1) (x+t)))
    hh (fun t ht => ⟨hd t,mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
      (poisson_antitone _ hx (le_add_of_nonneg_right ht)))⟩)
  simp only [f,Real.exp_zero,one_mul,add_zero] at hm
  rw [Real.exp_neg]
  field_simp
  linarith

end LateClique
