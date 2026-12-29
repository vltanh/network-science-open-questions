module

public import LateClique.Track

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d b i M t : ℕ} {G : Graph V} {x y : ℝ}

def width (d M : ℕ) : ℝ := 12*(d:ℝ)^2/M

lemma Stage.width_le (s : Stage d (M+t) G) (hm : 100*d^2 ≤ M) :
    stepSize d G ≤ width d M := by
  have h := s.degree
  have hM : 0 < M := (show 0 < 100*d^2 by positivity).trans_le hm
  refine le_trans s.step_le (le_trans (mul_le_mul_of_nonneg_left s.ratio_bound
    (show (0:ℝ) ≤ 2 by norm_num)) ?_)
  unfold width
  rw [← mul_div_assoc,show 2*(6*(d:ℝ)^2) = 12*d^2 by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.le_add_right _ _)

lemma poisson_one_le (hx : 0 ≤ x) (hi : 1 ≤ i) : exp (-x) ≤ poisson i x := by
  rw [poisson_eq]
  refine le_mul_of_one_le_right (Real.exp_pos _).le ?_
  have h : x^0 / Nat.factorial 0 ≤ trunc i x :=
    single_le_sum (f := fun j => x^j / (j.factorial:ℝ)) (fun _ _ => by positivity)
      (mem_range.mpr hi)
  simpa using h

lemma deficit_term_le (d r : ℕ) (hr : r ≤ d) (hx : 0 ≤ x) :
    r * exp (-x) ≤ poisson r x + d * poisson (r-1) x := by
  have ha := poisson_nonneg r hx
  have hb := poisson_nonneg (r-1) hx
  by_cases h : r ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h|h
    · rw [h,Nat.cast_zero,zero_mul]
      rw [h] at ha hb
      positivity
    rw [h,Nat.cast_one,one_mul]
    rw [h] at hb
    exact (poisson_one_le hx le_rfl).trans (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left ha)
  exact mul_le_mul (Nat.cast_le.mpr hr) (poisson_one_le hx (by omega))
    (Real.exp_pos _).le (by positivity)

lemma short_mass (s : Stage d (M+t) G) (hx : 0 ≤ x) (hy : x ≤ width d M) :
    (2*(M:ℝ)) * exp (-width d M) ≤ mass d 0 G x + d * mass d 1 G x := by
  have hd : 2*M ≤ deficit d univ G := by have := s.index; omega
  refine le_trans (mul_le_mul (by exact_mod_cast hd : 2*(M:ℝ) ≤ (deficit d univ G:ℝ))
    (Real.exp_le_exp.mpr (neg_le_neg hy)) (Real.exp_pos _).le (by positivity)) ?_
  rw [deficit,Nat.cast_sum,sum_mul,mass,mass,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun v _ => deficit_term_le _ _ (Nat.sub_le _ _) hx

lemma singles.next {v w : V} (h : singles d G) : singles d (link G v w) := by
  intro x
  exact (Nat.sub_le_sub_left (deg_mono (fun _ _ => Or.inl) x) d).trans (h x)

lemma singles_hold (h : singles d G) (t : ℕ) :
    run d (indicator (fun G => ¬ singles d G)) t G = 0 := by
  induction t generalizing G with
  | zero => simp [run,indicator,h]
  | succ t ih =>
    rw [run]
    split
    · simp only [ih h.next,sum_const_zero,zero_div]
    exact ih h

lemma singles_short (hx : 0 ≤ x) (hy : x ≤ width d M) (h : ¬ singles d G) :
    1 ≤ exp (width d M) * mass d 1 G x := by
  unfold singles at h
  push Not at h
  obtain ⟨v,hv⟩ := h
  have hl : exp (-width d M) ≤ mass d 1 G x := by
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg hy)) ?_
    refine le_trans (poisson_one_le hx (show 1 ≤ d - deg G v - 1 by omega)) ?_
    exact single_le_sum (f := fun w => poisson (d-deg G w-1) x)
      (fun _ _ => poisson_nonneg _ hx) (mem_univ v)
  have := mul_le_mul_of_nonneg_left hl (Real.exp_pos (width d M)).le
  simpa [← Real.exp_add] using this

lemma overshoot_singles (s : Stage d (M+t) G) (hm : 100*d^2 ≤ M)
    (hx : 0 ≤ x) (hy : x < stepSize d G) :
    run d (indicator (fun G => ¬ singles d G)) t G ≤ exp (width d M) * mass d 1 G x := by
  by_cases h : singles d G
  · rw [singles_hold h]
    exact mul_nonneg (Real.exp_pos _).le (mass_nonneg _ _ _ hx)
  exact (prob_bounds _ _ _ _).2.trans (singles_short hx (hy.le.trans (s.width_le hm)) h)

end LateClique
