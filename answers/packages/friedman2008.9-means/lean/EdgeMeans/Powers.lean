module

public import EdgeMeans.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeMeans

/-- Control the positive recurrence for normalized moments. See `lem:ratios`. -/
theorem ratios (s c : ℕ → ℝ) (K : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (h0 : s 0 = 1) (h1 : s 1 = 1) (hc : ∀ i < K, 0 ≤ c i ∧ c i ≤ u)
    (hs : ∀ i, s (i+2) = s (i+1) + c i * s i) (j : ℕ) (hj : j ≤ K) :
    1 ≤ s j ∧ s j ≤ (1+u)^j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => simp [h0]
    | 1 => simpa [h1] using hu
    | i+2 =>
      obtain ⟨ha,hb⟩ := ih i (by omega) (by omega)
      obtain ⟨hd,he⟩ := ih (i+1) (by omega) (by omega)
      obtain ⟨hf,hg⟩ := hc i (by omega)
      have ht : 1 ≤ 1+u := by linarith
      rw [hs i]
      constructor
      · exact hd.trans (le_add_of_nonneg_right (mul_nonneg hf (by linarith)))
      · calc
          _ ≤ (1+u)^(i+1) + u*(1+u)^(i+1) :=
            add_le_add he (mul_le_mul hg (hb.trans (pow_le_pow_right₀ ht (by omega)))
              (by linarith) hu)
          _ = _ := by rw [show i+2 = (i+1)+1 by omega, pow_succ (1+u) (i+1)]; ring

/-- Bound a threshold count by powers and a power by the count. See `lem:counts`. -/
theorem counts {V : Type} [Fintype V] (x : V → ℝ) (a : ℝ) (j k l : ℕ)
    (hx : ∀ i, 0 ≤ x i) (ha : 0 ≤ a) (hj : j ≤ k) (hk : k ≤ l) :
    a^k * above x a ≤ moment x k ∧
    moment x k ≤ a^(k-j) * moment x j + above x a + moment x l := by
  unfold above moment
  constructor
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    split
    · rename_i h
      rw [mul_one]
      exact pow_le_pow_left₀ ha h k
    · rw [mul_zero]
      exact pow_nonneg (hx i) _
  · rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h0 := mul_nonneg (pow_nonneg ha (k-j)) (pow_nonneg (hx i) j)
    have h1 := pow_nonneg (hx i) l
    split
    · rcases le_total (x i) 1 with h | h
      · linarith [pow_le_one₀ (hx i) h (n := k)]
      · linarith [pow_le_pow_right₀ h hk]
    · rename_i h
      have h2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hx i) (le_of_not_ge h) (k-j)) (pow_nonneg (hx i) j)
      rw [← pow_add, Nat.sub_add_cancel hj] at h2
      linarith

/-- Average over an independent centered summand before taking even powers. See `lem:independent`. -/
theorem independent {V : Type} [Fintype V] (p y : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hy : avg p y = 0)
    (k : ℕ) (hk : Even k) (x : ℝ) :
    x^k ≤ avg p (fun i => (x + y i)^k) := by
  have h := (hk.convexOn_pow (𝕜 := ℝ)).map_sum_le (p := fun i => x + y i)
    (fun i _ => hp i) hn (fun _ _ => Set.mem_univ _)
  unfold avg at *
  simpa only [smul_eq_mul, mul_add, sum_add_distrib, ← sum_mul, hn, hy, one_mul, add_zero] using h

/-- Separate the bounds on the positive and negative first moments. See `lem:signs`. -/
theorem signs (A B x y : ℝ)
    (ha : 0 < A) (ha' : A ≤ 36/100)
    (hb : 25/100 ≤ B) (hb' : B ≤ 26/100)
    (hx : x ≤ A^3/(2*B^2))
    (hy : 1 - Real.sqrt ((A+B)^2/2 + B^2 + A*B/3) ≤ y) :
    x < 38/100 ∧ 45/100 < y ∧ x-y < 0 := by
  have hb0 : 0 < B := by linarith
  have xx : x < 38/100 := by
    apply hx.trans_lt
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2*B^2)]
    linarith only [pow_le_pow_left₀ ha.le ha' 3,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 25/100) hb 2]
  have yy : 45/100 < y := by
    have h0 : (A+B)^2/2 + B^2 + A*B/3 < (55/100)^2 := by
      linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ A+B) (add_le_add ha' hb') 2,
        pow_le_pow_left₀ hb0.le hb' 2, mul_le_mul ha' hb' hb0.le (by norm_num)]
    have h1 := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 55/100)).mpr h0
    linarith
  exact ⟨xx, yy, by linarith⟩

end EdgeMeans
