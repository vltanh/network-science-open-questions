module

public import PerfectMark.Marking

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PerfectMark



/-- At each initial slot there are few exceptional partners for two link systems. See `lem:acc`. -/
theorem collision {I : Type} [Fintype I] (A B : I → I)
    (ha : Function.Involutive A) (hb : Function.Involutive B) (x : I) :
    (univ.filter fun y => B (A x) = A y ∨ A (B x) = B y ∨
      A x = B y ∨ B x = A y).card ≤ 4 := by
  classical
  let s : Finset I := {A (B (A x)), B (A (B x)), B (A x), A (B x)}
  refine le_trans (card_le_card (t := s) ?_) ?_
  · intro y hy
    simp only [s,mem_insert,mem_singleton]
    rcases (mem_filter.mp hy).2 with h|h|h|h
    · left; rw [h,ha y]
    · right; left; rw [h,hb y]
    · right; right; left; rw [h,hb y]
    · right; right; right; rw [h,ha y]
  · unfold s
    apply le_trans (card_insert_le _ _)
    apply Nat.add_le_add_right
    apply le_trans (card_insert_le _ _)
    apply Nat.add_le_add_right
    apply le_trans (card_insert_le _ _)
    simp

/-- The rational flow and its logarithmic primitive have the prescribed derivatives. See `lem:flow`. -/
theorem transport (a s : ℝ) (ha : a ≤ 1) (hs : 0 ≤ s) :
    HasDerivAt (flow a) ((flow a s)^2 - flow a s) s ∧
    HasDerivAt (fun t => Real.log (1-a+a*Real.exp (-t))) (-flow a s) s := by
  have ht : 0 < 1-a+a*Real.exp (-s) := by
    by_cases hn : 0 < a
    · linarith [mul_pos hn (Real.exp_pos (-s))]
    · nlinarith [mul_le_mul_of_nonpos_left
        (Real.exp_le_one_iff.mpr (show -s ≤ 0 by linarith)) (le_of_not_gt hn)]
  have hu := (((hasDerivAt_id' s).neg).exp).const_mul a
  have hv := hu.const_add (1-a)
  change HasDerivAt (fun t => a*Real.exp (-t)) (a*(Real.exp (-s)*(-1))) s at hu
  change HasDerivAt (fun t => 1-a+a*Real.exp (-t)) (a*(Real.exp (-s)*(-1))) s at hv
  constructor
  · convert hu.div hv ht.ne' using 1 <;> try rfl
    unfold flow
    field_simp
    ring
  · convert hv.log ht.ne' using 1
    unfold flow
    ring

/-- The centered Euler step contracts in the entrywise maximum norm. See `lem:shrink`. -/
theorem contraction {I : Type} [Fintype I]
    (A B : I → I → ℝ) (h e : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1)
    (he : 0 ≤ e) (hd : ∀ i j, |A i j - B i j| ≤ e)
    (ha : ∀ i, ∑ k, |A i k| ≤ 1/4) (hb : ∀ j, ∑ k, |B k j| ≤ 1/4)
    (i j : I) :
    |(1-h)*(A i j - B i j) + h * ∑ k, (A i k * A k j - B i k * B k j)| ≤
      (1-h/2)*e := by
  have H (k : I) : |A i k * A k j - B i k * B k j| ≤
      |A i k| * e + e * |B k j| := by
    rw [show A i k * A k j - B i k * B k j =
      A i k * (A k j - B k j) + (A i k-B i k)*B k j by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hd _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hd _ _) (abs_nonneg _))
  have H' : |∑ k, (A i k * A k j - B i k * B k j)| ≤ e/2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => H k).trans ?_)
    rw [sum_add_distrib,← sum_mul,← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_right (ha i) he, mul_le_mul_of_nonneg_left (hb j) he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hh,abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith [mul_le_mul_of_nonneg_left (hd i j) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left H' hh]

/-- A pointwise likelihood estimate transfers with relative precision to weighted sums. See `lem:like`. -/
theorem likelihood {I : Type} [Fintype I] (p w f : I → ℝ) (z t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i)
    (hw : ∀ i, |w i-z| ≤ t) :
    |(∑ i, p i * w i * f i) - z * (∑ i, p i * f i)| ≤
      t * ∑ i, p i * f i := by
  rw [Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [show p i * w i * f i - z * (p i * f i) = (w i-z)*(p i*f i) by ring,
    abs_mul,abs_of_nonneg (mul_nonneg (hp i) (hf i))]
  exact mul_le_mul_of_nonneg_right (hw i) (mul_nonneg (hp i) (hf i))

end PerfectMark
