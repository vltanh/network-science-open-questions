module

public import RangeTail.Walk

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace RangeTail

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ}

lemma Law.prob_nonneg (hμ : Law μ) (E : Ω → Prop) : 0 ≤ prob μ E :=
  sum_nonneg fun ω _ => hμ.nonneg ω

lemma Law.prob_mono (hμ : Law μ) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob μ E ≤ prob μ F := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hμ.nonneg ω)
  exact fun ω hω => mem_filter.mpr ⟨mem_univ _, h ω (mem_filter.mp hω).2⟩

lemma Law.prob_union (hμ : Law μ) (E F : Ω → Prop) :
    prob μ (fun ω => E ω ∨ F ω) ≤ prob μ E + prob μ F := by
  simp only [prob, sum_filter]
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  split_ifs <;> first | linarith [hμ.nonneg ω] | tauto

lemma Law.prob_exists {I : Type} (hμ : Law μ) (S : Finset I) (E : I → Ω → Prop) :
    prob μ (fun ω => ∃ i ∈ S, E i ω) ≤ ∑ i ∈ S, prob μ (E i) := by
  simp only [prob, sum_filter]
  rw [sum_comm (s := S)]
  refine sum_le_sum fun ω _ => ?_
  have h (i : I) : 0 ≤ if E i ω then μ ω else 0 := by split; exact hμ.nonneg _; simp
  split
  · rename_i he
    obtain ⟨i,hi,hie⟩ := he
    exact (show μ ω ≤ if E i ω then μ ω else 0 by simp [hie]).trans
      (single_le_sum (f := fun j => if E j ω then μ ω else 0) (fun j _ => h j) hi)
  · exact sum_nonneg fun i _ => h i

lemma Law.prob_exists_all {I : Type} [Fintype I] (hμ : Law μ) (E : I → Ω → Prop) :
    prob μ (fun ω => ∃ i, E i ω) ≤ ∑ i, prob μ (E i) := by
  simpa using hμ.prob_exists univ E

lemma exp_difference (u v : ℝ) : exp u - exp v ≤ (u - v) * exp u := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (v-u)) (exp_pos u).le
  rw [← exp_add, sub_add_cancel] at h
  linarith

private lemma exp_near {x y z r : ℝ} (hr : 0 ≤ r)
    (hy : y ≤ x + 2) (hz : z ≤ x + 2) (h : |y-z| ≤ r) :
    |exp y - exp z| ≤ r * (exp x * exp 2) := by
  rw [← exp_add, abs_le]
  obtain ⟨h1,h2⟩ := abs_le.mp h
  constructor
  · have h3 := (exp_difference z y).trans
      ((mul_le_mul_of_nonneg_right (show z-y ≤ r by linarith) (exp_pos z).le).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hz) hr))
    linarith
  · exact (exp_difference y z).trans
      ((mul_le_mul_of_nonneg_right h2 (exp_pos y).le).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hy) hr))

private lemma exp_step {x y z t d D : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hxy : y - x = t * D) (hD : |D| ≤ 2)
    (hy : y ≤ x + 2) (hz : z ≤ x + 2) (h : |y-z| ≤ 2*t*d) :
    exp y ≤ exp x * exp (4 * exp 2 * t^2 * d) + t * exp z * D := by
  have h1 := exp_difference y x
  rw [hxy] at h1
  have h2 : t * D * (exp y - exp z) ≤ 2*t * (2*t*d * (exp x * exp 2)) := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul t, abs_of_nonneg ht]
    apply mul_le_mul _ (exp_near (by positivity) hy hz h) (by positivity) (by positivity)
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hD ht
  have h3 := mul_le_mul_of_nonneg_left (add_one_le_exp (4 * exp 2 * t^2 * d)) (exp_pos x).le
  linarith

private lemma partial_diff {D : ℕ → ℝ} {j i : ℕ} (hji : j ≤ i)
    (hb : ∀ k < i, |D k| ≤ 2) :
    |(∑ k ∈ range i, D k) - ∑ k ∈ range j, D k| ≤ 2 * ((i : ℝ) - j) := by
  induction i, hji using Nat.le_induction with
  | base => simp
  | succ i _ ih =>
    rw [sum_range_succ, Nat.cast_succ, add_sub_right_comm]
    exact (abs_add_le _ _).trans <| by linarith [ih (fun k hk => hb k (by omega)), hb i (by omega)]

/-- Delayed differences need a nonpositive conditional mean only against tests
depending on increments strictly before the delay window. -/
def Delayed (μ : Ω → ℝ) (D : ℕ → Ω → ℝ) (m d : ℕ) : Prop :=
  ∀ i < m, ∀ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) →
    (∀ ω ω', (∀ j < i+1-d, D j ω = D j ω') → w ω = w ω') →
      ∑ ω, μ ω * w ω * D i ω ≤ 0

lemma delayed_mgf {D : ℕ → Ω → ℝ} {m d : ℕ} {t : ℝ}
    (hμ : Law μ) (hd : 0 < d) (ht : 0 ≤ t) (htd : t * d ≤ 1)
    (hb : ∀ i < m, ∀ ω, |D i ω| ≤ 2) (hc : Delayed μ D m d) :
    ∑ ω, μ ω * exp (t * ∑ i ∈ range m, D i ω) ≤ exp (m * (4 * exp 2 * t^2 * d)) := by
  let S (i : ℕ) (ω : Ω) := t * ∑ j ∈ range i, D j ω
  let B := 4 * exp 2 * t^2 * d
  suffices ∀ i ≤ m, ∑ ω, μ ω * exp (S i ω) ≤ exp (i * B) from this m le_rfl
  intro i hi
  induction i with
  | zero => simp [S, hμ.total]
  | succ i ih =>
    let j := i + 1 - d
    have hj : j ≤ i := by unfold j; omega
    have hjd : ((i+1 : ℕ) : ℝ) - j ≤ d := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show i+1 ≤ d + j by unfold j; omega)
    have hu (ω : Ω) (k : ℕ) (hjk : j ≤ k) (hk : k ≤ i+1) :
        |S k ω - S j ω| ≤ 2 * t * d := by
      have h := partial_diff (D := fun l => D l ω) hjk (fun l hl => hb l (by omega) ω)
      have h' : (k : ℝ) ≤ ((i+1 : ℕ) : ℝ) := by exact_mod_cast hk
      unfold S
      rw [← mul_sub, abs_mul, abs_of_nonneg ht, show 2 * t * d = t * (2 * d) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) ht
    have hstep (ω : Ω) : μ ω * exp (S (i+1) ω) ≤ μ ω * exp (S i ω) * exp B +
        t * (μ ω * exp (S j ω) * D i ω) := by
      have hxy : S (i+1) ω - S i ω = t * D i ω := by
        simp [S, sum_range_succ, mul_add]
      have ht1 : t ≤ 1 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith
      have hy : S (i+1) ω ≤ S i ω + 2 := by
        have h := mul_le_mul_of_nonneg_left (abs_le.mp (hb i hi ω)).2 ht
        linarith
      have hz : S j ω ≤ S i ω + 2 := by
        linarith [(abs_le.mp (hu ω i hj (by omega))).1]
      have he := exp_step ht (Nat.cast_nonneg d) hxy (hb i hi ω) hy hz
        (hu ω _ (by omega) le_rfl)
      exact (mul_le_mul_of_nonneg_left he (hμ.nonneg ω)).trans_eq (by unfold B; ring)
    have hs : ∑ ω, μ ω * exp (S j ω) * D i ω ≤ 0 := by
      apply hc i hi (fun ω => exp (S j ω)) (fun _ => (exp_pos _).le)
      intro ω ω' hω
      unfold S
      rw [sum_congr (s₁ := range j) rfl (fun k hk => hω k (mem_range.mp hk))]
    apply (sum_le_sum (s := univ) fun ω _ => hstep ω).trans
    rw [sum_add_distrib, ← sum_mul, ← mul_sum, Nat.cast_succ, add_mul, one_mul, exp_add]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hs)).trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) (exp_pos _).le)

/-- Exponential rate at lag u before accounting for the net of budgets. -/
def rate (A ρ : ℝ) (u : ℕ) := ρ^2 / (32 * exp 2 * A * u)

/-- Finite delayed upper tail at delay twice u for increments bounded by two. See `lem:delay`. -/
theorem delayed_tail {D : ℕ → Ω → ℝ} {u m : ℕ} {ρ A n : ℝ}
    (hμ : Law μ) (hu : 0 < u) (hA : 1 ≤ A) (hm : (m : ℝ) ≤ A * n)
    (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (hb : ∀ i < m, ∀ ω, |D i ω| ≤ 2) (hc : Delayed μ D m (2*u)) :
    prob μ (fun ω => ρ * n < ∑ i ∈ range m, D i ω) ≤ exp (-rate A ρ u * n) := by
  have ha : 0 < A := by linarith
  let t := ρ / (16 * exp 2 * A * u)
  have ht : 0 < t := by unfold t; positivity
  have htd : t * ((2*u : ℕ) : ℝ) ≤ 1 := by
    push_cast
    unfold t
    field_simp
    have h := mul_le_mul (show 1 ≤ exp 2 by linarith [add_one_le_exp 2]) hA
      (by norm_num) (exp_pos _).le
    linarith
  have h := delayed_mgf hμ (by positivity) ht.le htd hb hc
  let E (ω : Ω) := ρ * n < ∑ i ∈ range m, D i ω
  have h1 : prob μ E * exp (t * (ρ*n)) ≤ exp (m * (4 * exp 2 * t^2 * ((2*u : ℕ) : ℝ))) := by
    rw [prob, sum_mul, sum_filter]
    apply le_trans _ h
    apply sum_le_sum
    intro ω _
    split
    · rename_i hω
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_of_lt hω) ht.le)) (hμ.nonneg ω)
    · exact mul_nonneg (hμ.nonneg ω) (exp_pos _).le
  apply ((le_div_iff₀ (exp_pos (t * (ρ*n)))).mpr h1).trans
  rw [← exp_sub, exp_le_exp]
  apply (sub_le_sub_right (mul_le_mul_of_nonneg_right hm (by positivity)) _).trans_eq
  unfold t rate
  push_cast
  field_simp
  ring

end RangeTail
