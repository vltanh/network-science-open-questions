module

public import LateClique.Clique

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique


lemma process_mono {n : ℕ} {E E' : Graph (Fin n) → Prop} (d : ℕ)
    (h : ∀ G, E G → E' G) : process d E ≤ process d E' := by
  apply run_mono
  intro G
  unfold indicator
  split
  · rename_i H
    simp [h G H]
  split <;> simp

lemma regular_bounds (n d : ℕ) :
    0 ≤ joint n d ∧ joint n d ≤ finish n d ∧ finish n d ≤ 1 :=
  ⟨(prob_bounds _ _ _ _).1,process_mono _ (fun _ h => h.1),(prob_bounds _ _ _ _).2⟩

/-- Joint and conditional lower bounds on the logarithmic scale. See `thm:lower`. -/
theorem logarithmicLower (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, Even (d*n) →
      0 < finish n d ∧ c ≤ joint n d * (Real.log n)^(d^2-1) ∧
        c ≤ conditional n d * (Real.log n)^(d^2-1) := by
  obtain ⟨c,hc,N,hN⟩ := cliqueLower d hd
  refine ⟨c,hc,max N ⌈exp 1⌉₊,?_⟩
  intro n hn he
  obtain ⟨hn',hn''⟩ := max_le_iff.mp hn
  have hl : 0 ≤ (log n)^(d^2-1) := pow_nonneg (zero_le_one.trans <| log_one hn'') _
  have h : c ≤ joint n d * (log n)^(d^2-1) :=
    (hN n hn' he).trans (mul_le_mul_of_nonneg_right (process_mono _
      (fun _ h => ⟨h.1,h.2.1⟩)) hl)
  have hp : 0 < joint n d := pos_of_mul_pos_left (hc.trans_le h) hl
  obtain ⟨_,hj,hf⟩ := regular_bounds n d
  have hf' := hp.trans_le hj
  refine ⟨hf',h,h.trans (mul_le_mul_of_nonneg_right ?_ hl)⟩
  unfold conditional
  exact (le_div_iff₀ hf').mpr (by simpa using mul_le_mul_of_nonneg_left hf hp.le)

/-- The exponential series dominates each power separately on the positive half-line. -/
lemma log_power_bound {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (log n)^r ≤ (n:ℝ)*r.factorial := by
  have ha := Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ))
  have hb := Real.sum_le_exp_of_nonneg ha (r+1)
  rw [Real.exp_log (by positivity)] at hb
  have hf : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [← div_le_iff₀ hf]
  exact (single_le_sum (f := fun i : ℕ => (log n)^i / i.factorial)
    (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self r))).trans hb

lemma polynomial_lower {r n : ℕ} {c p : ℝ} (hn : 1 ≤ n) (hc : 0 < c)
    (h : c ≤ p * (log n)^r) : c * (n:ℝ) / r.factorial ≤ (n:ℝ)^2 * p := by
  have ha := Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ))
  have hp := pos_of_mul_pos_left (hc.trans_le h) (by positivity)
  have hf : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf]
  have h' := h.trans <| mul_le_mul_of_nonneg_left (log_power_bound hn r) hp.le
  linarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

/-- Divergence of the rescaled probability in Wormald's cubic conjecture. See `cor:wormald`. -/
theorem wormald :
    Filter.Tendsto (fun m : ℕ => ((2*m : ℕ) : ℝ)^2 * conditional (2*m) 3)
      Filter.atTop Filter.atTop := by
  obtain ⟨c,hc,N,hN⟩ := logarithmicLower 3 (by decide)
  apply Filter.tendsto_atTop.mpr
  intro b
  obtain ⟨M,hM⟩ := exists_nat_gt (b * ((8).factorial:ℝ) / c)
  apply Filter.eventually_atTop.mpr
  refine ⟨max M N + 1,?_⟩
  intro m hm
  have h := (hN (2*m) (by omega) (by rw [mul_left_comm]; exact even_two_mul _)).2.2
  change c ≤ _ * (log _)^8 at h
  refine le_trans ?_ (polynomial_lower (by omega) hc h)
  have hf : 0 < ((8).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [le_div_iff₀ hf,mul_comm c,← div_le_iff₀ hc]
  exact hM.le.trans (by exact_mod_cast (show M ≤ 2*m by omega))

end LateClique
