module

public import SparseColours.PhiDelay

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {t : ℝ} (q : ℕ) [NeZero q] (r : ℕ)
open Real (exp)

def hitEntropy (t : ℝ) (L : ℕ) (x : Graph V) :=
  entropy (fun ω : Fin L → Pair V => htExp q r t x ω)

lemma ht_pos (t : ℝ) (x : Graph V) {L : ℕ} (ω : Fin L → Pair V) :
    0 < htExp q r t x ω := Real.exp_pos _

lemma hit_split (hn : 2 ≤ Fintype.card V) (t : ℝ) (L : ℕ) (x : Graph V) :
    hitEntropy q r t (L+1) x ≤ exp (t * feasible q r x) *
      (avg (fun e => hitEntropy q r t L (e ::ₘ x)) + omission q r t L x) := by
  let _ := pair_nonempty hn
  let f := fun ω : Fin (L+1) → Pair V =>
    htExp q r t (ω 0 ::ₘ x) (Fin.tail ω)
  have he : (fun ω : Fin (L+1) → Pair V => htExp q r t x ω) =
      fun ω => exp (t * feasible q r x) * f ω := by
    funext ω
    simp only [f,htExp,total_succ (feasible q r) x ω,mul_add,Real.exp_add]
  unfold hitEntropy
  rw [he,entropy_times (fun _ => ht_pos _ _ _ _ _) (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine entropy_split (f := f) (fun e ω => ht_pos q r t (e ::ₘ x) ω)
    (fun ω => ht_pos q r t x ω) ?_
  intro e ω
  simp [f]

lemma hit_entropy (hn : 2 ≤ Fintype.card V) (ht : 0 ≤ t) (L : ℕ) (x : Graph V) :
    timeWeight t x * hitEntropy q r t L x ≤
      L * (t^2 * exp t * exp t) * triangle (firstTime q r t) (activity q r) (L+1) x := by
  let _ := pair_nonempty hn
  induction L generalizing x with
  | zero => simp [hitEntropy,entropy,htExp,total,history]
  | succ L ih =>
    let T := triangle (firstTime (V := V) q r t) (activity q r)
    have hh := avg_le (fun a => ih (a ::ₘ x))
    simp only [time_step,mul_avg] at hh
    have ha := testCost_bound q r hn ht L x
    have hp : 0 ≤ timeWeight t x := (Real.exp_pos _).le
    have h₁ := (mul_le_mul_of_nonneg_left (hit_split q r hn t L x) hp)
    have h₂ : exp (t * feasible q r x) ≤ exp t := by
      refine Real.exp_monotone (mul_le_of_le_one_right ht ?_)
      unfold feasible
      split <;> simp
    have h₄ : avg (fun e => T (L+1) (e ::ₘ x)) ≤ T (L+2) x :=
      le_add_of_nonneg_left (mul_nonneg (first_nn _ _ _ _)
        (forward_nonneg (activity_nonneg q r) _ _))
    have h₅ : T (L+1) x ≤ T (L+2) x :=
      triangle_le (first_nn _ _ _) (activity_nonneg q r) _ _
    let b := avg (fun e => hitEntropy q r t L (e ::ₘ x)) + omission q r t L x
    have hr : timeWeight t x * (exp (t * feasible q r x) * b) ≤
        ((L:ℝ) + 1) * (t^2 * exp t * exp t) * T (L+2) x := by
      have hc : 0 ≤ t^2 * exp t * exp t := by positivity
      by_cases hb : b ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos hp
          (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hb)).trans
            (mul_nonneg (by positivity)
              (triangle_nn (first_nn _ _ _) (activity_nonneg q r) _ _))
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂
        (le_of_not_ge hb)) hp).trans ?_
      have he := hh.trans (mul_le_mul_of_nonneg_left h₄
        (mul_nonneg (Nat.cast_nonneg _) hc))
      have hf := (mul_le_mul_of_nonneg_left ha (Real.exp_pos t).le).trans
        ((le_of_eq (by ring : exp t * (t^2 * exp t * T (L+1) x) =
          t^2 * exp t * exp t * T (L+1) x)).trans (mul_le_mul_of_nonneg_left h₅ hc))
      unfold b
      linarith only [he,hf]
    rw [Nat.cast_succ]
    exact h₁.trans hr



lemma entropy_bound (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        hitEntropy q r t L (0 : Graph V) ≤
          C * L * t^2 * hitMoment q r t L (0 : Graph V) := by
  obtain ⟨K,hK,h⟩ := triangle_bound Γ
  refine ⟨K * exp 1 * exp 1,by positivity,?_⟩
  intro V _ hn q _ hq r L hL t ht ht'
  have h₁ := h hn q hq r L hL t ht
  have h₂ := hit_entropy q r hn ht L (0 : Graph V)
  rw [time_empty,one_mul] at h₂
  have he := Real.exp_monotone ht'
  refine h₂.trans ((mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left he (sq_nonneg t)) he
      (Real.exp_pos _).le (by positivity)) (Nat.cast_nonneg L)) h₁
    (triangle_nn (first_nn _ _ _) (activity_nonneg _ _) _ _) (by positivity)).trans ?_)
  exact le_of_eq (by ring)

end SparseColours.Occ
