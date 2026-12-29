module

public import LateClique.Tilt

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d b i M t : ℕ} {G : Graph V} {x y : ℝ}


variable {f g : Graph V → ℝ → ℝ} {c : ℝ}

lemma observe_mono (d t : ℕ) (G : Graph V) (hx : 0 ≤ x)
    (h : ∀ G x, 0 ≤ x → f G x ≤ g G x) : observe d f t G x ≤ observe d g t G x := by
  induction t generalizing G x with
  | zero => exact h _ _ hx
  | succ t ih =>
    rw [observe,observe]
    split
    · rename_i hs
      exact div_le_div_of_nonneg_right
        (sum_le_sum fun _ _ => ih _ (sub_nonneg.mpr hs.2)) (by positivity)
    exact h _ _ hx

lemma observe_scale (d t : ℕ) (f : Graph V → ℝ → ℝ) (G : Graph V) (x c : ℝ) :
    observe d (fun J y => c * f J y) t G x = c * observe d f t G x := by
  induction t generalizing G x with
  | zero => rfl
  | succ t ih =>
    rw [observe,observe]
    split
    · simp only [ih,← mul_sum,mul_div_assoc]
    rfl

lemma starting_stage (V : Type) [Fintype V] (hd : 1 ≤ d)
    (hm : 100*d^2 ≤ M) (ht : t+M = d * Fintype.card V / 2) :
    Stage d (M+t) (emptyGraph : Graph V) :=
  ⟨hd,by omega,empty_valid _ _,by rw [deficit_empty,card_univ]; omega⟩

lemma observed_tilt (s : Stage d (M+t) G) (hm : 100*d^2 ≤ M)
    (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) :
    observe d (tilt d c) t G x ≤ tilt d c G x := by
  induction t generalizing G x with
  | zero => exact le_rfl
  | succ t ih =>
    rw [observe]
    split
    · rename_i h
      have hstep := tilt_step s hc hc' (sub_nonneg.mpr h.2)
      rw [sub_add_cancel] at hstep
      refine le_trans (div_le_div_of_nonneg_right (sum_le_sum ?_) s.card_pos.le) hstep
      rintro ⟨v,w⟩ he
      exact ih (s.next (hm.trans (Nat.le_add_right M t)) he) (sub_nonneg.mpr h.2)
    exact le_rfl

def growth (d M i : ℕ) := exp (600*(d:ℝ)^4*(1/(M:ℝ)-1/(i:ℝ)))

lemma growth_lower (d : ℕ) (hm : 0 < M) (h : M ≤ i) : 1 ≤ growth d M i := by
  apply Real.one_le_exp_iff.mpr
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)))

lemma growth_upper (d M i : ℕ) : growth d M i ≤ exp (600*(d:ℝ)^4/M) := by
  apply Real.exp_le_exp.mpr
  have : 0 ≤ 600*(d:ℝ)^4 * (1/(i:ℝ)) := by positivity
  simp only [div_eq_mul_inv] at this ⊢
  linarith

lemma growth_step (d M : ℕ) (hi : 0 < i) :
    growth d M i * (1 + 600*(d:ℝ)^4/((i+1:ℕ):ℝ)^2) ≤ growth d M (i+1) := by
  have h : 1/((i+1:ℕ):ℝ)^2 ≤ 1/(i:ℝ)-1/((i+1:ℕ):ℝ) := by
    push_cast
    field_simp
    linarith
  let a := 600*(d:ℝ)^4
  have hl : 1 + a/((i+1:ℕ):ℝ)^2 ≤ exp (a/((i+1:ℕ):ℝ)^2) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  unfold growth
  apply le_trans (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold a
  have h1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 600*(d:ℝ)^4)
  simp only [div_eq_mul_inv] at h1 ⊢
  linarith

lemma observed_mass (s : Stage d (M+t) G) (hm : 100*d^2 ≤ M) (hx : 0 ≤ x) (b : ℕ) :
    observe d (mass d b) t G x ≤ growth d M (M+t) * mass d b G x := by
  have hm0 : 0 < M := lt_of_lt_of_le (by have h := s.degree; positivity) hm
  induction t generalizing G x with
  | zero => simp [observe,growth]
  | succ t ih =>
    rw [observe]
    split
    · rename_i h
      let y := x-stepSize d G
      have hy := sub_nonneg.mpr h.2
      have hc :
          (∑ p ∈ options d univ G, observe d (mass d b) t (link G p.1 p.2) y) ≤
            growth d M (M+t) * ∑ p ∈ options d univ G, mass d b (link G p.1 p.2) y := by
        rw [mul_sum]
        apply sum_le_sum
        rintro ⟨v,w⟩ he
        exact ih (s.next (hm.trans (Nat.le_add_right M t)) he) hy
      have hstep := mass_step s hy b
      rw [sub_add_cancel] at hstep
      refine le_trans (div_le_div_of_nonneg_right hc s.card_pos.le) ?_
      rw [mul_div_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le) ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (growth_step d M (by omega : 0 < M+t)) (mass_nonneg _ _ _ hx)
    exact le_mul_of_one_le_left (mass_nonneg _ _ _ hx) (growth_lower d hm0 (by omega))

/-- Expected Poisson mass for the stopped discrete exposure. See `lem:mean`. -/
theorem exposureMean {V : Type} [Fintype V] (d b M t : ℕ) (hd : 1 ≤ d)
    (hm : 100*d^2 ≤ M) (ht : t+M = d * Fintype.card V / 2) (T : ℝ) (hT : 0 ≤ T) :
    observe d (mass d b) t (emptyGraph : Graph V) T ≤
      Real.exp (600*(d:ℝ)^4/M) * (Fintype.card V * poisson (d-b) T) := by
  have h := observed_mass (starting_stage V hd hm ht) hm hT b
  rw [mass_empty] at h
  exact h.trans <| mul_le_mul_of_nonneg_right (growth_upper _ _ _)
    (mul_nonneg (by positivity) (poisson_nonneg _ hT))

/-- Exponential lower deviation bound for the stopped mass. See `lem:tailtest`. -/
theorem exposureTail {V : Type} [Fintype V] (d M t : ℕ) (hd : 1 ≤ d)
    (hm : 100*d^2 ≤ M) (ht : t+M = d * Fintype.card V / 2)
    (T z c : ℝ) (hT : 0 ≤ T) (hc : 0 < c) (hc' : c ≤ 1/2) :
    observe d (fun G x => if mass d 0 G x ≤ z then 1 else 0) t
        (emptyGraph : Graph V) T ≤
      Real.exp (c*z/(2*(1-c)) - c * (Fintype.card V * poisson d T)/2) := by
  let f (G : Graph V) (x : ℝ) := if mass d 0 G x ≤ z then (1:ℝ) else 0
  let Q := exp (c*z/(2*(1-c)))
  have hQ : 0 < Q := Real.exp_pos _
  have hf (G : Graph V) (x : ℝ) (hx : 0 ≤ x) : f G x ≤ Q * tilt d c G x := by
    unfold f
    split
    · rename_i h
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilt_lower d G hc hc' hx) hQ.le)
      unfold Q
      rw [← Real.exp_add,Real.one_le_exp_iff]
      rw [← add_div]
      exact div_nonneg (by linarith [mul_le_mul_of_nonneg_left h hc.le]) (by linarith)
    exact mul_nonneg hQ.le (tilt_pos _ _ hc hc' hx).le
  have h := observe_mono d t (emptyGraph : Graph V) hT hf
  rw [observe_scale] at h
  have h' := (observed_tilt (starting_stage V hd hm ht) hm hc hc' hT).trans
    (tilt_upper d _ hc hc' hT)
  rw [mass_empty,Nat.sub_zero] at h'
  apply le_trans (h.trans (mul_le_mul_of_nonneg_left h' hQ.le))
  unfold Q
  rw [← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

end LateClique
