module

public import MayerRatios.RareCount

@[expose] public section

namespace MayerRatios.Rare

open Filter Topology Finset MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {n l : ℕ} {d : ℕ} {f : Space d → ℝ}

open Real

lemma stratum_tilt (hn : Fintype.card ι = n) (hl : l ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    ((stratum ι l).card:ℝ) * (s^l*s^l) ≤
      n.factorial * exp ((n+1:ℝ)*s) * (s^l*n.choose l) := by
  have hc : ((stratum ι l).card:ℝ) ≤
      (n.choose l:ℝ) * ((n.descFactorial (n-l):ℝ)*(n+1:ℝ)^l) := by
    exact_mod_cast stratum_bound hn hl
  have hd : (l.factorial:ℝ)*n.descFactorial (n-l) = n.factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le n l)
    rw [Nat.sub_sub_self hl] at h
    exact_mod_cast h
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = n.factorial * (((n+1:ℝ)*s)^l/l.factorial) * (s^l*n.choose l) := by
      rw [←hd,mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_div_factorial_le_exp _ (by positivity) l) (by positivity)) (by positivity)

/-- A binomial sum for omitted parent labels and an exponential series for spare children. -/
lemma tilt (hn : Fintype.card ι = n) {s : ℝ} (hs : 0 ≤ s) :
    (∑ t : Tree ι, s^t.leaves.card*s^t.leaves.card) ≤
      n.factorial * exp ((2*n+1)*s) := by
  have hmaps (t : Tree ι) (_ : t ∈ univ) : t.leaves.card ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ t.leaves).trans_eq hn))
  have hsum (l : ℕ) (hl : l ∈ range (n+1)) :
      (∑ t ∈ stratum ι l, s^t.leaves.card*s^t.leaves.card) ≤
        n.factorial * exp ((n+1:ℝ)*s) * (s^l*n.choose l) := by
    have he (t : Tree ι) (ht : t ∈ stratum ι l) :
        s^t.leaves.card*s^t.leaves.card = s^l*s^l := by rw [(mem_filter.mp ht).2]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
    exact stratum_tilt hn (Nat.le_of_lt_succ (mem_range.mp hl)) hs
  rw [←sum_fiberwise_of_maps_to (g := fun t : Tree ι => t.leaves.card) hmaps]
  refine (sum_le_sum hsum).trans ?_
  have he : (∑ l ∈ range (n+1), s^l*n.choose l) = (s+1)^n := by simp [add_pow]
  rw [←mul_sum,he,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hb := pow_le_pow_left₀ (by positivity : 0 ≤ s+1) (add_one_le_exp s) n
  refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans_eq ?_
  rw [←exp_natCast_mul,←exp_add]
  congr 1
  ring

lemma total_upper (hf : Repulsive f) (hn : Fintype.card ι = n) :
    rooted f n ≤ exp (n+1:ℝ) := by
  have hs : ∑ t : Tree ι, t.integralWeight f ≤ ∑ _ : Tree ι, (1:ℝ) :=
    sum_le_sum fun t _ => (t.integral_range hf).2
  rw [Tree.sum_integral hf,hn,sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
  have ht : (Fintype.card (Tree ι):ℝ) ≤ (n+1:ℝ)^n := by exact_mod_cast parent_bound hn
  refine le_trans ?_ (pow_div_factorial_le_exp _ (by positivity) n)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hs.trans ht

end
end MayerRatios.Rare
