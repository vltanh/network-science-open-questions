module

public import HigherBlocks.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HigherBlocks

private theorem cell (p c t x y : ℝ) (hp : 0 ≤ p) (hc : 0 ≤ c) (ht : c ≤ t) :
    |2 * (p*x*(c*y)) - p*x*(t*y)| ≤ p * |x| * (t * |y|) := by
  rw [show 2*(p*x*(c*y)) - p*x*(t*y) = p*x*((2*c-t)*y) by ring,
    abs_mul, abs_mul, abs_mul, abs_of_nonneg hp]
  have h : |2*c-t| ≤ t := abs_le.mpr ⟨by linarith, by linarith⟩
  gcongr

/-- Control a dominated form between centered unit vectors. See `thm:compression`. -/
theorem compression {V : Type} [Fintype V] (p : V → ℝ) (T C : V → V → ℝ)
    (β : ℝ) (hp : probability p) (hc : below C T) (x y : V → ℝ)
    (hm : |form p T x y| ≤ β)
    (hn : form p T (fun i => |x i|) (fun i => |y i|) ≤ 1) :
    |form p C x y| ≤ (1+β)/2 := by
  have h : |2*form p C x y - form p T x y| ≤
      form p T (fun i => |x i|) (fun i => |y i|) := by
    unfold form act
    simp only [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
      cell _ _ _ _ _ (hp.1 i) (hc i j).1 (hc i j).2)
  obtain ⟨h1,h2⟩ := abs_le.mp (h.trans hn)
  obtain ⟨h3,h4⟩ := abs_le.mp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Iterate lower bounds on survival while controlling the centered norm. See `thm:survival`. -/
theorem survival (a b : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t) (hu : t^2 ≤ 1/256)
    (ha : a 0 = 1) (hb : b 0 = 0)
    (hc : ∀ j, (1-t^2)*a j - t*b j ≤ a (j+1))
    (hd : ∀ j, b (j+1) ≤ t*a j + 3/4*b j) (k : ℕ) :
    (1-6*t^2)^k ≤ a k ∧ b k ≤ 5*t*a k := by
  have ht0 : 0 ≤ 1 - 6*t^2 := by linarith
  induction k with
  | zero =>
    rw [ha, hb, pow_zero]
    exact ⟨le_rfl, by positivity⟩
  | succ k ih =>
    have hak : 0 ≤ a k := (pow_nonneg ht0 k).trans ih.1
    have hlow : (1-6*t^2)*a k ≤ a (k+1) := by
      nlinarith only [hc k, mul_le_mul_of_nonneg_left ih.2 ht]
    constructor
    · rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih.1 ht0).trans hlow
    · apply (hd k).trans
      nlinarith only [ih.2, mul_le_mul_of_nonneg_left hlow ht,
        mul_le_mul_of_nonneg_right hu (mul_nonneg ht hak), mul_nonneg ht hak]

/-- Pass from survival over a block of steps to a one-step loss. See `thm:perron`. -/
theorem perron (m : ℕ) (ρ δ : ℝ) (hm : 0 < m) (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (hd : 0 ≤ δ) (he : (m:ℝ)*δ ≤ 1/256) (hb : 1-6*m*δ ≤ ρ^m) :
    19/20 ≤ ρ^m ∧ 1-ρ ≤ 7*δ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hρ : 19/20 ≤ ρ^m := by linarith
  refine ⟨hρ, ?_⟩
  have hsum : (m:ℝ)*(19/20) ≤ ∑ i ∈ range m, ρ^i := by
    have h (i : ℕ) (hi : i ∈ range m) : 19/20 ≤ ρ^i :=
      hρ.trans (pow_le_pow_of_le_one hr hu (mem_range.mp hi).le)
    simpa using sum_le_sum h
  have h1 := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hu)
  rw [geom_sum_mul_of_le_one hu] at h1
  apply le_of_mul_le_mul_left _ hm'
  nlinarith only [h1, hb, mul_nonneg hm'.le hd]

/-- Sum the contributions of a bounded input under contraction. See `lem:iterate`. -/
theorem iterate (x : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hx : ∀ i, x (i+1) ≤ 3/4*x i + b) (j : ℕ) :
    x j ≤ (3/4)^j * x 0 + 4*b := by
  induction j with
  | zero => simp; linarith
  | succ j ih =>
    rw [pow_succ]
    linarith only [hx j, ih]

/-- Combine centered contraction with the first-visit pairing. See `thm:first`. -/
theorem firstVisit (x : ℕ → ℝ) (t v δ ρ h : ℝ) (j k : ℕ)
    (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (hr : 0 ≤ ρ) (hu : ρ ≤ 1) (hp : 1-ρ ≤ 7*δ)
    (h0 : x 0 ≤ v) (hx : ∀ i, x (i+1) ≤ 3/4*x i + t*δ)
    (hc : |ρ^k * (1-ρ) - h| ≤ 5*t*x j) :
    |1-ρ-h| ≤ 5*t*v*(3/4)^j + 20*t^2*δ + 49*k*δ^2 := by
  have hj := iterate x (t*δ) (mul_nonneg ht hd) hx j
  have h1 : x j ≤ (3/4)^j * v + 4*(t*δ) := hj.trans (by gcongr)
  have h2 : 1 - ρ^k ≤ (k:ℝ)*(1-ρ) := by
    have h := one_add_mul_le_pow (a := ρ-1) (by linarith) k
    rw [show 1 + (ρ - 1) = ρ by ring] at h
    linarith
  have h3 : (1-ρ^k)*(1-ρ) ≤ 49*k*δ^2 := by
    calc
      _ ≤ ((k:ℝ)*(1-ρ))*(1-ρ) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ ≤ ((k:ℝ)*(7*δ))*(7*δ) := by
        have hw : 0 ≤ 1-ρ := by linarith
        gcongr
      _ = _ := by ring
  have h4 := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr hu : ρ^k ≤ 1))
    (sub_nonneg.mpr hu)
  obtain ⟨hl,hh⟩ := abs_le.mp hc
  apply abs_le.mpr
  constructor
  · nlinarith only [hl, h4, mul_le_mul_of_nonneg_left h1 ht,
      show 0 ≤ 49*(k:ℝ)*δ^2 by positivity]
  · nlinarith only [hh, h3, mul_le_mul_of_nonneg_left h1 ht]

end HigherBlocks
