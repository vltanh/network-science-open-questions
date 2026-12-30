module

public import MayerRatios.FrontDonateTaylor

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n m : ℕ} {f a b v : Space d → ℝ} {M s t : ℝ} {A B : Set (Space d)}

namespace Donation

lemma diagonal {u : ℕ → ℝ} {v : ℕ × ℕ → ℝ}
    (hu : Summable u) (hv : ∀ p, 0 ≤ v p)
    (hk : ∀ n, ∑ j ∈ range (n+1), v (n-j,j) ≤ u n) :
    Summable v ∧ ∑' p, v p ≤ ∑' n, u n := by
  let g := fun p : ℕ × ℕ => if p.2 ≤ p.1 then v (p.1-p.2,p.2) else 0
  have hn : 0 ≤ g := by
    intro p
    change 0 ≤ g p
    unfold g
    split
    · exact hv _
    exact le_rfl
  have h₀ (n j : ℕ) (h : j ∉ range (n+1)) : g (n,j) = 0 := by
    simp only [mem_range] at h
    simp [g,show ¬j ≤ n by omega]
  have hg (n : ℕ) : (∑' j, g (n,j)) ≤ u n := by
    rw [tsum_eq_sum (h₀ n)]
    refine (sum_congr rfl (fun j hj => ?_)).trans_le (hk n)
    exact ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))
  have hh : Summable g := (summable_prod_of_nonneg hn).mpr
    ⟨fun n => summable_of_ne_finset_zero (h₀ n),
      Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun j => hn (n,j))) hg hu⟩
  let e := fun p : ℕ × ℕ => (p.1+p.2,p.2)
  have hi : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simp only [e,Prod.mk.injEq] at h ⊢
    omega
  have he (p) : g (e p) = v p := by simp [e,g]
  have hs : Summable v := (hh.comp_injective hi).congr he
  refine ⟨hs,(Summable.tsum_le_tsum_of_inj e hi (fun p _ => hn p)
    (fun p => (he p).ge) hs hh).trans ?_⟩
  rw [hh.tsum_prod]
  exact hh.prod.tsum_le_tsum hg hu

lemma exp_row (hf : Repulsive f) (ha : mild a) (hb : mild b) (x : Space d) (n : ℕ) :
    (∑' j, level f b x n j a / (j.factorial:ℝ)) = atRoot f (transfer f a b) x n := by
  let g := fun j (Y : Fin n → Space d) => body f b x j (fun _ => a) Y / (j.factorial:ℝ)
  let h := fun Y : Fin n → Space d => pinnedK f x Y * ∏ i, transfer f a b (Y i)
  have he (Y) : HasSum (fun j => g j Y) (h Y) := by
    have hs := (Real.summable_pow_div_factorial (contact f b Y)).hasSum
    rw [← show Real.exp (contact f b Y) = ∑' j, contact f b Y ^ j / (j.factorial:ℝ) by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]] at hs
    have ht := hs.mul_left (pinnedK f x Y * ∏ i, a (Y i))
    simp only [g,body,h,transfer,prod_mul_distrib,← mul_assoc,← Real.exp_sum]
    simpa only [← mul_div_assoc] using! ht
  have hi : Integrable h := k_weight_int hf (transfer_mild hf ha hb) _ _
  have ht := hasSum_integral_of_dominated_convergence (F:=g) (f:=h) (μ:=volume) g
    (fun j => ((body_int hf hb (fun _ => ha) x j).div_const _).aestronglyMeasurable)
    (fun j => .of_forall fun Y => (Real.norm_of_nonneg (div_nonneg
      (body_nn hf hb (fun _ => ha) x j Y) (Nat.cast_nonneg _))).le)
    (.of_forall fun Y => (he Y).summable)
    (hi.congr (.of_forall fun Y => (he Y).tsum_eq.symm)) (.of_forall he)
  rw [atRoot, ← show (∑' j, ∫ Y, g j Y) = _ from ht.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun j => ?_
  unfold g
  rw [level, integral_div, div_right_comm]

end Donation

open Donation

/-- A bounded field controls the transfer of the contribution of the removed sites. -/
theorem donate (hf : Repulsive f) (ha : mild a) (hb : mild b) (hc : controlled f (a+b) M) :
    controlled f (transfer f a b) M := by
  intro x
  let v := fun p : ℕ × ℕ => level f b x p.1 p.2 a / (p.2.factorial:ℝ)
  have hn (p) : 0 ≤ v p := div_nonneg (level_nn hf hb ha x _ _) (by positivity)
  have ht (n : ℕ) : ∑ j ∈ range (n+1), v (n-j,j) ≤ atRoot f (a+b) x n := by
    have he := minor_le hf ha hb x n 0 zero_le_one
    rw [show mix a b 1 = a+b by ext; simp [mix]] at he
    simpa only [minor,v,Nat.zero_add,one_pow, mul_one_div, level,body,pow_zero,mul_one,atRoot]
      using he
  obtain ⟨hg,hl⟩ := diagonal (hc x).1 hn ht
  have he : atRoot f (transfer f a b) x = fun n => ∑' j, v (n,j) :=
    funext fun n => (exp_row hf ha hb x n).symm
  rw [he,← hg.tsum_prod]
  exact ⟨hg.prod,hl.trans (hc x).2⟩

end
end MayerRatios.Front
