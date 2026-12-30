module

public import MayerRatios.GhostBranches
public import MayerRatios.Activity

@[expose] public section

namespace MayerRatios.Ghost

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f g : Space d → ℝ}

/-- Marker of the exceptional set in the leaf bound. -/
def few (n l : ℕ) : ℝ := if (l:ℝ) < 1/400*n then 1 else 0

lemma few_anti (n : ℕ) : Antitone (few n) := by
  intro i j hij
  have h : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
  unfold few
  split_ifs <;> linarith

lemma few_bound (hd : 0 < d) (hf : Repulsive f) {n : ℕ} (hn : 12 ≤ n) :
    (∑ t : Tree (Fin n), few n #t.leaves * t.integralWeight f) ≤
      Real.exp (-(n:ℝ)/100) * (n.factorial * rooted f n) := by
  obtain ⟨h₀,h₁,h₂⟩ := initialGrowth hd hf
  have h := Rare.rare_exponential hf (Fintype.card_fin n) hn
  have hb := Rare.base_power h₂ h₀ h₁ (treeBounds hf).1 n
  rw [neg_div,Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
  simp [few,ite_mul]

lemma small_choices {n j L : ℕ} {b : ℕ × ℕ}
    (hj : 1024*j ≤ n) (hb : (b.2:ℝ) < 1/16384*n)
    (hs : valid (j+n) L b) (hk : b.1 ≤ n) (hm : n-b.1 ≤ b.2) : (L:ℝ) < 1/400*n := by
  have h : 16384*b.2 < n := by
    exact_mod_cast (show 16384*(b.2:ℝ) < n by linarith)
  unfold valid at hs
  have h' : 400*L < n := by omega
  have he : 400*(L:ℝ) < n := by exact_mod_cast h'
  linarith

namespace Family
variable (F : Family f g)

lemma short_branch {n j : ℕ} (hj : 1024*j ≤ n) (T : Tree (Fin (j+n))) (b : ℕ × ℕ) :
    (if (b.2:ℝ) < 1/16384*n then F.A (j+n) T b * block b n else 0) ≤
      few n #T.leaves * (F.A (j+n) T b * block b n) := by
  by_cases hb : (b.2:ℝ) < 1/16384*n
  · rw [ite_eq_left hb]
    by_cases hs : valid (j+n) #T.leaves b
    · by_cases hk : b.1 ≤ n
      · by_cases hm : n-b.1 ≤ b.2
        · rw [few,ite_eq_left (small_choices hj hb hs hk hm),one_mul]
        simp [block,hk,Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]
      simp [block,hk]
    rw [F.support _ _ _ hs,zero_mul,mul_zero]
  rw [ite_eq_right hb]
  exact mul_nonneg (by unfold few; split <;> positivity)
    (mul_nonneg (F.nonneg _ _ _) (block_nonneg _ _))

lemma short_bound {t : ℝ} (ht : 0 < t) {n j : ℕ} (hj : 1024*j ≤ n) :
    rare t (1/16384) (F.coeff t (j+n)) n ≤
      prefactor (j+n) * t^n * ∑ T : Tree (Fin (j+n)), few n #T.leaves * face T f g n := by
  rw [rare,tsum_eq_sum (s := box (j+n)) (fun b hb => by rw [F.outside _ _ _ b hb,ite_self])]
  simp only [degree,expand F (j+n),mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_le_sum fun b _ => ?_
  have h := sum_le_sum (s := univ) fun T _ => mul_le_mul_of_nonneg_left
    (F.short_branch hj T b) (show 0 ≤ prefactor (j+n) * t^n by unfold prefactor; positivity)
  by_cases hb : (b.2:ℝ) < 1/16384*n <;> simpa only [hb,ite_true,ite_false,
    mul_zero,sum_const_zero] using h

end Family

end
end MayerRatios.Ghost
