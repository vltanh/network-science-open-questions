module

public import PercolationEndpoint.Contraction

@[expose] public section

open Finset

namespace PercolationEndpoint

/-- Finite unions retain a full step of the decay budget. -/
theorem first_exit {I : Type*} {b p : ℝ} {k : ℕ} {h w u : I → ℝ}
    (s : Finset I) (hb : 0 < b) (hp : p < 1)
    (hh : ∀ i, b ≤ h i) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) p)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hprev : ∀ i, budget b p k * phi (u i) ≤ h i) :
    budget b p (k+1) * phi (1 - miss s (fun i ↦ w i * u i)) ≤
      ∑ i ∈ s, w i * h i := by
  have hu' := fun i ↦ prob_mul hp (hw i) (hu i)
  refine (mul_le_mul_of_nonneg_left (phi_union s _ hu') (budget_pos hb hp _).le).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ ↦ phi_step hb hp (hh i) (hw i) (hu i) (hprev i)

variable {V I : Type*} {p b : ℝ} {h : V → ℝ}
    {w : V → I → ℝ} {dest : V → I → V} {u : V → ℕ → ℝ}

lemma exit_induction (H : ExitBound p b h w dest u) (k : ℕ) (x : V) :
    budget b p k * phi (u x k) ≤ h x := by
  induction k generalizing x with
  | zero =>
    rw [phi_iff (H.prob x 0).2]
    simp only [budget, Nat.cast_zero, mul_zero, add_zero, mul_one]
    have h0 : 0 ≤ h x + b := by linarith [H.floor x, H.positive]
    nlinarith [H.floor x, mul_le_mul_of_nonneg_right (H.prob x 0).2 h0]
  | succ k ih =>
    have hden : 0 < h x + budget b p (k+1) :=
      add_pos (H.positive.trans_le (H.floor x)) (budget_pos H.positive H.parameter.2 _)
    rw [phi_iff (H.prob x _).2, ← le_div_iff₀ hden]
    apply H.union
    intro s
    have hprob := fun i ↦ H.prob (dest x i) k
    have hmiss := miss_bounds s _ (fun i ↦ prob_mul H.parameter.2 (H.weight x i) (hprob i))
    rw [le_div_iff₀ hden, ← phi_iff hmiss.2]
    exact (first_exit s H.positive H.parameter.2 (fun i ↦ H.floor (dest x i))
      (H.weight x) hprob (fun i ↦ ih (dest x i))).trans (H.mass x s)

/-- Countably many first exits may overlap. The bound uses only finite partial sums. -/
theorem exit_rate (H : ExitBound p b h w dest u) (x : V) (k : ℕ) :
    u x k ≤ 2*h x / (h x + b*(1+(1-p)*k)) := by
  have hden : 0 < h x + budget b p k :=
    add_pos (H.positive.trans_le (H.floor x)) (budget_pos H.positive H.parameter.2 _)
  exact (le_div_iff₀ hden).mpr ((phi_iff (H.prob x _).2).mp (exit_induction H k x))

theorem no_infinite_exits (H : ExitBound p b h w dest u) (x : V) (v : ℝ)
    (hv : 0 ≤ v) (bound : ∀ k, v ≤ u x k) : v = 0 := by
  by_contra hne
  have hv' := lt_of_le_of_ne hv (Ne.symm hne)
  have hb := H.positive
  have hp : 0 < 1-p := sub_pos.mpr H.parameter.2
  have hx := hb.trans_le (H.floor x)
  have hpos : 0 < v*b*(1-p) := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (2*h x / (v*b*(1-p)))
  rw [div_lt_iff₀ hpos] at hk
  have hvk := (bound k).trans (exit_rate H x k)
  rw [le_div_iff₀ (by positivity)] at hvk
  nlinarith [mul_pos hv' (add_pos hx hb)]

end PercolationEndpoint
