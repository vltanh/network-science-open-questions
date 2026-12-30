module

public import SparseColours.RepeatEdges
public import SparseColours.AllTimes
public import SparseColours.CrossLaw

@[expose] public section

open Filter Finset
open Real (exp sqrt)
open scoped Classical
noncomputable section

namespace SparseColours.Repeated

open Occ

/-- Mixed survival probabilities and the sum of absolute errors through a linear horizon. -/
def FiniteComparison : Prop :=
  ∀ Γ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q], 3 ≤ q →
    ∀ r : ℕ, (∀ k d : ℕ, k+d ≤ Γ*n →
      |mixedSurvival q n r k d - (1 - failureProb (Fin n) q r (k+d))| ≤ C / sqrt n) ∧
      (∑ m ∈ range (Γ*n+1), |failureProb (Fin n) q r m - drawFailure q n r m|) ≤ C

variable {n q R r m : ℕ} [NeZero q]

private lemma exhausted {V : Type} [Fintype V] (hm : lengthAll V < m) :
    failureProb V q r m = 1 := by
  have := Fintype.card_pos_iff.mp (fresh_pos (V:=V) le_rfl)
  have h (ω : Fresh V (lengthAll V)) : total (feasible q r) 0 ω.val ≤ (m:ℝ) := by
    refine (length_le (feasible_anti q r) _ _).trans ?_
    refine (mul_le_of_le_one_right (by positivity)
      (by unfold feasible; split <;> norm_num)).trans ?_
    exact_mod_cast hm
  simp only [failureProb,ite_eq_left (h _),avg_const]

private lemma tail_error (hn : 2*q ≤ n) (hr : r ≤ R*n) (hm : longCap q R*n ≤ m) :
    |failureProb (Fin n) q r m - drawFailure q n r m| ≤ exp (-slope q * m) := by
  have hn' : 2*q ≤ Fintype.card (Fin n) := by simpa using hn
  have hr' : r ≤ R * Fintype.card (Fin n) := by simpa using hr
  have hm' : longCap q R * Fintype.card (Fin n) ≤ m := by simpa using hm
  have hx : drawSurvival q n r m ≤ exp (-slope q * m) := by
    rw [drawSurvival,← last_avg]
    exact full_tail q hn' hr' hm'
  have hy : 1 - failureProb (Fin n) q r m ≤ exp (-slope q * m) := by
    rcases le_or_gt m (lengthAll (Fin n)) with h|h
    · rw [failure_formula q r h,sub_sub_cancel]
      exact full_fresh_tail q hn' hr' hm' h
    · rw [exhausted h,sub_self]
      exact (Real.exp_pos _).le
  have h₁ : 0 ≤ drawSurvival q n r m := draws_nonneg (feasible_nonneg q r) _ _
  have h₂ := (failure_bounds (Fin n) q r m).2
  rw [drawFailure,abs_le]
  constructor <;> linarith only [h₁,h₂,hx,hy]

private lemma tail_point (hn : 1 ≤ n) (hm : longCap q R*n ≤ m) :
    exp (-slope q * m) ≤ 1 / sqrt n := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have h : (n:ℝ) ≤ slope q * m := by
    unfold Occ.slope
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm]
    have h' : 16*q*n ≤ m := (Nat.mul_le_mul_right n
      (Nat.le_mul_of_pos_right (16*q) (by omega : 0 < q+R+1))).trans hm
    exact_mod_cast h'
  have h₁ : sqrt n ≤ (n:ℝ) := by
    nlinarith only [sqrtn_one hn,Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [neg_mul,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (h₁.trans (h.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))))

private lemma sum_bound {D : ℕ → ℝ} {C s : ℝ} {L : ℕ} (hs : 0 < s)
    (hD : ∀ i, 0 ≤ D i) (hhead : (∑ i ∈ range L, D i) ≤ C)
    (htail : ∀ i, L ≤ i → D i ≤ exp (-s * i)) :
    Summable D ∧ (∑' i, D i) ≤ C + 1 / (1-exp (-s)) := by
  have h (j : ℕ) : (∑ i ∈ range j, D i) ≤ C + 1 / (1-exp (-s)) := by
    apply uniform_series hs (K:=L) (f:=fun j => ∑ i ∈ range j, D i)
    · intro i _ hi
      exact (sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun k _ _ => hD k)).trans hhead
    · intro i _ hi
      rw [sum_range_succ,← Real.exp_natCast_mul,mul_comm (i:ℝ)]
      exact add_le_add le_rfl (htail i hi)
  exact ⟨summable_of_sum_range_le hD h,Real.tsum_le_of_sum_range_le hD h⟩

theorem global_bound (finite : FiniteComparison) (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      let D := fun m => |failureProb (Fin n) q r m - drawFailure q n r m|
      Summable D ∧ (∑' m, D m) ≤ C ∧ ∀ m, D m ≤ C / sqrt n := by
  let Γ := longCap q R
  obtain ⟨C,hC,h⟩ := finite Γ
  have hs := slope_pos q
  have hz : 0 < 1-exp (-slope q) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  let B := C + 1 / (1-exp (-slope q))
  have hB : C ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨max B 1,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2*q)] with n hh hn
  intro r hr D
  obtain ⟨hx,hy⟩ := hh q hq r
  have htail (i : ℕ) (hi : Γ*n+1 ≤ i) : D i ≤ exp (-slope q * i) :=
    tail_error hn hr (Nat.le_of_succ_le hi)
  obtain ⟨hsum,hub⟩ := sum_bound hs (D:=D) (fun _ => abs_nonneg _) hy htail
  refine ⟨hsum,hub.trans (le_max_left _ _),?_⟩
  intro m
  rcases le_or_gt m (Γ*n) with hm|hm
  · have hp := hx 0 m (by simpa using hm)
    rw [zero_add,mixed_base] at hp
    have hD : D m = |drawSurvival q n r m - (1 - failureProb (Fin n) q r m)| := by
      unfold D drawFailure
      congr 1
      ring
    rw [hD]
    exact hp.trans (div_le_div_of_nonneg_right (hB.trans (le_max_left _ _)) (by positivity))
  · exact (htail _ hm).trans ((tail_point (by omega) hm.le).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

end SparseColours.Repeated
