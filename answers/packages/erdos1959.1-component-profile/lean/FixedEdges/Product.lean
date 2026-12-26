module

public import FixedEdges.Cutoffs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Total variation control from connected-count approximations. -/

public noncomputable section
open Real Filter Topology SimpleGraph Finset
open scoped Classical
namespace FixedEdges

variable {n m K H : ℕ} {α δ : ℝ} {r : ℕ × ℕ → ℝ} {G : SimpleGraph (Fin n)}

private lemma prod_error {I : Type} (f : I → ℝ) (s : Finset I) :
    |1 - ∏ i ∈ s, f i| ≤ exp (∑ i ∈ s, |1-f i|) - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, exp_add]
    have hh : |f a| ≤ exp |1-f a| := by
      calc
        _ = |f a - 0| := by rw [sub_zero]
        _ ≤ |f a - 1| + |1 - (0:ℝ)| := abs_sub_le _ _ _
        _ ≤ _ := by rw [abs_sub_comm (f a), sub_zero, abs_one]; exact add_one_le_exp _
    apply (abs_sub_le _ (f a) _).trans
    rw [show f a - f a * ∏ i ∈ s, f i = f a * (1 - ∏ i ∈ s, f i) by ring, abs_mul]
    have h := mul_le_mul hh ih (abs_nonneg _) (exp_pos _).le
    linarith [add_one_le_exp |1-f a|]

/-- On each retained atom the graph weight is the product of its entry ratios. -/
theorem weight_of_profile {I : Type} [Fintype I] {k e : I → ℕ}
    (hp : profile k e G) (h : retained K H G) (r : ℕ × ℕ → ℝ) :
    weight K H r G = ∏ i, r (k i,e i) := by
  let := Fintype.ofFinite G.ConnectedComponent
  obtain ⟨p, he⟩ := hp
  rw [weight, ite_eq_left h, ← p.prod_comp (fun c => r (entry G c))]
  simp only [he]

/-- Bound the full product error, independently of the number of factors. -/
theorem retained_error (h : retained K H G) (ha : 0 ≤ α) (hd : 0 ≤ δ)
    (hr : controlled K H r α δ) :
    |1 - weight K H r G| ≤ exp (α*H + δ) - 1 := by
  let := Fintype.ofFinite G.ConnectedComponent
  rw [weight, ite_eq_left h]
  apply (prod_error (fun c => r (entry G c)) univ).trans
  apply sub_le_sub _ le_rfl
  apply exp_le_exp.mpr
  have he {j : G.ConnectedComponent} (hj : excess G j = 0) : r (entry G j) = 1 :=
    hr.2.1 _ (Nat.sub_eq_zero_iff_le.mp hj)
  obtain ⟨hk, h'|⟨c,hc,hrest⟩⟩ := h
  · calc
      _ ≤ ∑ j, α * (excess G j : ℝ) := by
        apply sum_le_sum
        intro j hj
        by_cases ht : excess G j = 0
        · simp [ht, he ht]
        exact hr.2.2.1 _ (hk j (Nat.pos_of_ne_zero ht))
          ((single_le_sum (f := excess G) (fun _ _ => Nat.zero_le _) hj).trans h')
      _ ≤ _ := by
        rw [← mul_sum, ← Nat.cast_sum]
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h') ha).trans (le_add_of_nonneg_right hd)
  · rw [sum_eq_single_of_mem c (mem_univ c) (fun j _ hj => by simp [he (hrest j hj)])]
    exact (hr.2.2.2 _ (hk c (lt_of_le_of_lt (Nat.zero_le _) hc)) hc).trans
      (le_add_of_nonneg_left (by positivity))

/-- The total variation error is bounded by the probability of omission
and the accumulated relative error. -/
theorem cutoff_error (ha : 0 ≤ α) (hd : 0 ≤ δ) (hr : controlled K H r α δ)
    (P : SimpleGraph (Fin n) → Prop) (m : ℕ) :
    |tilted n m (weight K H r) P - prob n m P| ≤
      exp (α*H + δ) - 1 + prob n m (fun G => ¬retained K H G) := by
  apply omitted (retained K H) _
  · exact sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  · intro G _
    unfold weight
    split
    · exact prod_nonneg (fun _ _ => hr.1 _)
    · exact le_rfl
  · exact fun _ _ h => retained_error h ha hd hr
  · intro G _ h
    simp [weight, h]

/-- For arbitrary edge counts and moving events, uniform local ratio
bounds and a negligible cutoff probability imply asymptotic accuracy. -/
theorem cutoff_limit (m K H : ℕ → ℕ) (r : ℕ → ℕ × ℕ → ℝ) (α δ : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ α n) (hd : ∀ n, 0 ≤ δ n)
    (hr : ∀ n, controlled (K n) (H n) (r n) (α n) (δ n))
    (he : Tendsto (fun n => α n * H n + δ n) atTop (𝓝 0))
    (ho : Tendsto (fun n => prob n (m n) (fun G => ¬retained (K n) (H n) G)) atTop (𝓝 0))
    (P : ∀ n, SimpleGraph (Fin n) → Prop) :
    Tendsto (fun n => |tilted n (m n) (weight (K n) (H n) (r n)) (P n) -
      prob n (m n) (P n)|) atTop (𝓝 0) := by
  have h := (((Real.continuous_exp.tendsto 0).comp he).sub (tendsto_const_nhds (x := 1))).add ho
  rw [exp_zero, sub_self, add_zero] at h
  exact squeeze_zero' (.of_forall (fun _ => abs_nonneg _))
    (.of_forall (fun n => cutoff_error (ha n) (hd n) (hr n) (P n) (m n))) h

end FixedEdges
