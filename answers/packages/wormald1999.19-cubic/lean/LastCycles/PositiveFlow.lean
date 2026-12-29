module

public import LastCycles.ODE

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

open intervalIntegral

lemma profile_nonneg (_hd : 1 ≤ d) (E : Finset (A × A)) (q : A → ℕ)
    (hx : 0 ≤ x) : 0 ≤ profile d E q x := by
  induction ihq : room d q using Nat.strong_induction_on generalizing q E x with
  | ind n ih =>
    by_cases hq : ∀ u, q u ≤ d
    · rw [profile_eq hq,response]
      apply mul_nonneg (Real.exp_pos _).le
      apply add_nonneg (by split <;> positivity)
      apply integral_nonneg hx
      intro y hy
      apply mul_nonneg (Real.exp_pos _).le
      have he : 0 ≤ coeff d y := by
        rw [coeff_eq d hy.1]; exact inv_nonneg.mpr (poisson_nonneg _ hy.1)
      exact add_nonneg (sum_nonneg fun u _ =>
        ih _ ((room_raise hq u).trans_eq ihq) _ _ hy.1 rfl)
        (mul_nonneg he (sum_nonneg fun e _ =>
          ih _ ((room_reserve hq e).trans_eq ihq) _ _ hy.1 rfl))
    rw [profile_zero hq]

lemma input_nonneg (hd : 1 ≤ d) (E : Finset (A × A)) (q : A → ℕ)
    (hx : 0 ≤ x) : 0 ≤ input (profile d) d E q x := by
  rw [input,coeff_eq d hx]
  exact add_nonneg (sum_nonneg fun _ _ => profile_nonneg hd _ _ hx)
    (mul_nonneg (inv_nonneg.mpr (poisson_nonneg _ hx))
      (sum_nonneg fun _ _ => profile_nonneg hd _ _ hx))

def loadAt (E : Finset (A × A)) (a : A) : ℕ :=
  ∑ e ∈ E, ((if a = e.1 then 1 else 0) + (if a = e.2 then 1 else 0))

omit [Fintype A] in
lemma reserve_load (he : e ∈ E) (a : A) :
    reserve q e a + loadAt (E.erase e) a = q a + loadAt E a := by
  unfold reserve raise loadAt
  rw [← add_sum_erase _ _ he]
  omega

lemma profile_pos (hd : 1 ≤ d) (hE : ∀ a, q a + loadAt E a ≤ d) (hx : 0 < x) :
    0 < profile d E q x := by
  induction E using Finset.strongInductionOn generalizing q with
  | _ E ih =>
    have hq : ∀ a, q a ≤ d := fun a => (Nat.le_add_right _ _).trans (hE a)
    rw [profile_eq hq,response]
    apply mul_pos (Real.exp_pos _)
    have hp (z : ℝ) (hz : z ∈ Set.Icc 0 x) :
        0 ≤ exp (-(-(#(charged q):ℝ)*z)) * input (profile d) d E q z :=
      mul_nonneg (Real.exp_pos _).le (input_nonneg hd _ _ hz.1)
    split
    · exact add_pos_of_pos_of_nonneg (by positivity) (integral_nonneg hx.le hp)
    rename_i hh
    obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp hh
    have hl : ∀ a, reserve q e a + loadAt (E.erase e) a ≤ d := by
      intro a; rw [reserve_load he]; exact hE a
    have h := ih (E.erase e) (erase_ssubset he) hl
    apply add_pos_of_nonneg_of_pos (by simp)
    apply integral_pos hx
    · have := input_cont hd E q
      fun_prop
    · exact fun z hz => hp z ⟨hz.1.le,hz.2⟩
    refine ⟨x,⟨hx.le,le_rfl⟩,mul_pos (Real.exp_pos _) ?_⟩
    rw [input,coeff_eq d hx.le]
    refine add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => profile_nonneg hd _ _ hx.le)
      (mul_pos (inv_pos.mpr (poisson_pos hd hx.le)) ?_)
    exact sum_pos' (fun _ _ => profile_nonneg hd _ _ hx.le) ⟨e,he,h⟩

lemma load_perimeter (l : ℕ) (a : Fin l) : loadAt (perimeter l) a = 2 := by
  rw [loadAt,perimeter,sum_image]
  · simp only [sum_add_distrib]
    have hh := Equiv.sum_comp (finRotate l) (fun x => if a = x then (1:ℕ) else 0)
    have hx : (∑ x : Fin l, if a = (finRotate l) x then (1:ℕ) else 0) = 1 := by simpa using hh
    have hy : (∑ x : Fin l, if a = x then (1:ℕ) else 0) = 1 := by simp
    refine Eq.trans ?_ (congrArg₂ (· + ·) hy hx)
    apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro u _ <;> congr 1
  exact fun _ _ _ _ h => congrArg Prod.fst h

lemma rate_pos (hd : 2 ≤ d) {l : ℕ} (hl : 3 ≤ l) (hx : 0 < x) :
    0 < cycleRate l (profile d) x := by
  have : 0 < l := by omega
  apply div_pos _ (by positivity)
  apply profile_pos (by omega) _ hx
  simpa only [load_perimeter,zero_add] using (fun _ : Fin l => hd)

end LastCycles
