module

public import RangeTail.Poisson

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace RangeTail

/-- Unsatisfied cap after processing the first i retained observations. -/
def residual (k : ℕ) (y : ℕ → ℕ) (i : ℕ) : ℕ := k - ∑ t ∈ range i, y t

/-- Unspent part of a fixed prediction budget. -/
def unspent (b : ℝ) (p : ℕ → ℝ) (i : ℕ) : ℝ := max 0 (b - ∑ t ∈ range i, p t)

/-- The coefficient only uses retained observations at indices below i-d. -/
def factor (d k : ℕ) (b : ℝ) (p : ℕ → ℝ) (y : ℕ → ℕ) (i : ℕ) : ℝ :=
  cdf (residual k y (i-d)) (unspent b p (i+1))

lemma factor_bounds (d k : ℕ) (b : ℝ) (p : ℕ → ℝ) (y : ℕ → ℕ) (i : ℕ) :
    0 ≤ factor d k b p y i ∧ factor d k b p y i ≤ 1 :=
  ⟨cdf_nonneg _ (le_max_left _ _), cdf_le_one _ (le_max_left _ _)⟩

lemma shift_sum (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (m d : ℕ) :
    ∑ i ∈ range m, (f (i-d) - f i) ≤ d * f 0 := by
  rw [sum_sub_distrib, sub_le_iff_le_add]
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    cases m with
    | zero => simp; exact mul_nonneg (by positivity) (hf 0)
    | succ m =>
      rw [sum_range_succ', sum_range_succ f, Nat.cast_succ]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.zero_sub]
      linarith [ih m, hf m]

lemma unspent_step (b : ℝ) (p : ℕ → ℝ) (i : ℕ) (hp : 0 ≤ p i) :
    unspent b p (i+1) ≤ unspent b p i ∧
    unspent b p i ≤ unspent b p (i+1) + p i := by
  unfold unspent
  rw [sum_range_succ]
  constructor
  · apply max_le_max le_rfl; linarith
  · have h := max_sub_max_le_max 0 (b - ∑ t ∈ range i, p t) 0
      (b - (∑ t ∈ range i, p t + p i))
    linarith [max_le (show (0:ℝ)-0 ≤ p i by linarith)
      (show b - ∑ t ∈ range i, p t - (b - (∑ t ∈ range i, p t + p i)) ≤ p i by linarith)]

private lemma shortage_hit (z y : ℕ) (hy : y ≤ 1) (s : ℝ) :
    shortage z s - shortage (z-y) s ≤ cdf z s * y := by
  rcases show y = 0 ∨ y = 1 by omega with rfl | rfl
  · simp
  · cases z <;> simp [shortage_succ]

lemma shortage_step {z u y : ℕ} {s t p β : ℝ} (hz : z ≤ u) (hy : y ≤ 1)
    (ht : 0 ≤ t) (hst : t ≤ s) (hsp : s ≤ t + p) (hp : 0 ≤ p) (hb : p ≤ β) :
    shortage z s - shortage (z-y) t ≤
      cdf u t * (y - p) + β * p + (t - s + p) + β * ((u : ℝ) - z) := by
  have hs := ht.trans hst
  have hc := shortage_tangent z hs ht
  have hdec := (cdf_decrease z ht hst).2
  have h1 := mul_le_mul_of_nonneg_left (show cdf z t - cdf z s ≤ β by linarith) hp
  have h2 := mul_le_mul_of_nonneg_left (cdf_le_one z hs) (show 0 ≤ t - s + p by linarith)
  obtain ⟨hm,hl⟩ := cdf_increment hz ht
  have h3 := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) y)
  have h4 := mul_le_mul hl hb hp (sub_nonneg.mpr (Nat.cast_le.mpr hz))
  linarith [shortage_hit z y hy t]

private lemma shortage_telescope (m d k : ℕ) (p : ℕ → ℝ) (y : ℕ → ℕ)
    {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (hp : ∀ i < m, 0 ≤ p i ∧ p i ≤ β)
    (hy : ∀ i < m, y i ≤ 1) :
    shortage k b - (residual k y m : ℝ) ≤
      |(∑ i ∈ range m, p i) - b| + β * ∑ i ∈ range m, p i +
        β * (d * k) + ∑ i ∈ range m, factor d k b p y i * ((y i : ℝ) - p i) := by
  let f (i : ℕ) := shortage (residual k y i) (unspent b p i)
  have hdiff (i : ℕ) (hi : i ∈ range m) : f i - f (i+1) ≤
      factor d k b p y i * ((y i : ℝ) - p i) + β * p i +
        (unspent b p (i+1) - unspent b p i + p i) +
        β * ((residual k y (i-d) : ℝ) - residual k y i) := by
    have hip := hp i (mem_range.mp hi)
    have hiu := unspent_step b p i hip.1
    have hz : residual k y i ≤ residual k y (i-d) :=
      Nat.sub_le_sub_left (sum_le_sum_of_subset (range_mono (Nat.sub_le i d))) _
    have hr : residual k y (i+1) = residual k y i - y i := by
      simp [residual, sum_range_succ, Nat.sub_add_eq]
    dsimp [f]
    rw [hr]
    exact shortage_step hz (hy i (mem_range.mp hi)) (le_max_left _ _)
      hiu.1 hiu.2 hip.1 hip.2
  have h := sum_le_sum hdiff
  rw [sum_range_sub', sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, sum_range_sub, ← mul_sum, ← mul_sum] at h
  have hs := mul_le_mul_of_nonneg_left
    (shift_sum (fun i => (residual k y i : ℝ)) (fun _ => by positivity) m d) hβ
  have h0 : residual k y 0 = k := by simp [residual]
  have h1 : unspent b p 0 = b := by simp [unspent, hb]
  have h2 : f 0 = shortage k b := by simp [f, h0, h1]
  have h3 : f m ≤ residual k y m := shortage_le _ (le_max_left _ _)
  have h4 : unspent b p m - b + ∑ i ∈ range m, p i ≤ |(∑ i ∈ range m, p i) - b| := by
    unfold unspent
    rcases le_total 0 (b - ∑ t ∈ range m, p t) with h | h
    · rw [max_eq_right h]
      linarith [abs_nonneg ((∑ i ∈ range m, p i) - b)]
    · rw [max_eq_left h]
      linarith [le_abs_self ((∑ i ∈ range m, p i) - b)]
  rw [h0] at hs
  linarith

/-- A deterministic estimate for the contribution of one vertex to the tangent excess. See `lem:potential`. -/
theorem potential (m d k x : ℕ) (p : ℕ → ℝ) (y : ℕ → ℕ) {a b β : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 ≤ β) (hp : ∀ i < m, 0 ≤ p i ∧ p i ≤ β)
    (hy : ∀ i < m, y i ≤ 1) (hx : ∑ i ∈ range m, y i ≤ x) :
    gap k a x ≤ ((residual k y m : ℝ) - ↑(k-x)) +
      2 * |(∑ i ∈ range m, p i) - b| + β * ∑ i ∈ range m, p i + β * (d * k) +
      ∑ i ∈ range m, (factor d k b p y i - cdf k a) * ((y i : ℝ) - p i) := by
  let A := ∑ i ∈ range m, p i
  have hA : 0 ≤ A := sum_nonneg fun i hi => (hp i (mem_range.mp hi)).1
  have hc := shortage_tangent k ha hA
  have hd := shortage_lipschitz k hA hb
  have hm := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (cdf_nonneg k ha)
  rw [Nat.cast_sum] at hm
  rw [gap_expansion]
  simp only [sub_mul (factor _ _ _ _ _ _), sum_sub_distrib, ← mul_sum]
  unfold A at hc hd
  linarith [shortage_telescope m d k p y hb hβ hp hy]

end RangeTail
