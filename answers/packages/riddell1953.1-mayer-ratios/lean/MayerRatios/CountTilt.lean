module

public import MayerRatios.Defs

@[expose] public section

namespace MayerRatios.Counts

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Finite and nonzero grand partition sums at every positive activity. -/
structure Weights (q : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ q n
  pos : 0 < q 0
  summable : ∀ t : ℝ, Summable fun n => q n * Real.exp t ^ n

variable {q : ℕ → ℝ} {a c t : ℝ}

def prob (q : ℕ → ℝ) (t : ℝ) (n : ℕ) :=
  q n * Real.exp t ^ n / grand q t

lemma Weights.total (h : Weights q) (t : ℝ) : 0 < grand q t := by
  have h₀ (n : ℕ) : 0 ≤ q n * Real.exp t ^ n :=
    mul_nonneg (h.nonneg n) (by positivity)
  exact (h.summable t).tsum_pos h₀ 0 (by simpa using h.pos)

lemma Weights.prob_nonneg (h : Weights q) (t : ℝ) (n : ℕ) : 0 ≤ prob q t n :=
  div_nonneg (mul_nonneg (h.nonneg n) (by positivity)) (h.total t).le

lemma Weights.one (h : Weights q) (t : ℝ) : HasSum (prob q t) 1 := by
  have hh : HasSum (fun n => q n * Real.exp t ^ n) (grand q t) := (h.summable t).hasSum
  simpa only [prob,div_self (h.total t).ne'] using! hh.div_const (grand q t)

def part (q : ℕ → ℝ) (a t : ℝ) (A : Set ℝ) (n : ℕ) :=
  if shortfall a t n ∈ A then prob q t n else 0

lemma Weights.sum (h : Weights q) (a t : ℝ) (A : Set ℝ) :
    HasSum (part q a t A) (event q a t A) := by
  have hh : Summable (fun n => if shortfall a t n ∈ A then q n * Real.exp t ^ n else 0) :=
    (h.summable t).indicator {n | shortfall a t n ∈ A}
  rw [event]
  convert hh.hasSum.div_const (grand q t) using 1
  ext n
  simp only [part,prob]
  split <;> simp

lemma Weights.bound (h : Weights q) (a t : ℝ) (A : Set ℝ) : event q a t A ≤ 1 := by
  refine hasSum_le (fun n => ?_) (h.sum a t A) (h.one t)
  rw [part]
  split
  · exact le_rfl
  exact h.prob_nonneg _ _

lemma Weights.cover (h : Weights q) (a t : ℝ) {F A B : Set ℝ} (hsub : F ⊆ A ∪ B) :
    event q a t F ≤ event q a t A + event q a t B := by
  refine hasSum_le (fun n => ?_) (h.sum a t F) ((h.sum a t A).add (h.sum a t B))
  have hn := h.prob_nonneg t n
  have hs : shortfall a t n ∈ F → shortfall a t n ∈ A ∨ shortfall a t n ∈ B :=
    fun hN => hsub hN
  simp only [part]
  split_ifs <;> first | tauto | linarith

lemma Weights.compl (h : Weights q) (a t : ℝ) (A : Set ℝ) :
    event q a t A + event q a t Aᶜ = 1 := by
  have hh := (h.sum a t A).add (h.sum a t Aᶜ)
  refine hh.unique ?_
  convert h.one t using 1
  ext n
  simp only [part,Set.mem_compl_iff]
  split_ifs <;> simp_all

/-- The normalized logarithm of the exponential moment at parameter 1-c. -/
def tilt (q : ℕ → ℝ) (a t c : ℝ) :=
  (1-c)*t + (Real.log (grand q (c*t))-Real.log (grand q t)) / a

lemma change_activity (h : Weights q) (ha : 0 < a) (t c : ℝ) (n : ℕ) :
    prob q t n = Real.exp (a * (tilt q a t c - (1-c)*shortfall a t n)) * prob q (c*t) n := by
  have ht := (h.total t).ne'
  have hc := (h.total (c*t)).ne'
  rw [tilt,shortfall,show a * ((1-c)*t + (Real.log (grand q (c*t))-Real.log (grand q t)) / a -
      (1-c)*(t*(1-(n:ℝ)/a))) =
      Real.log (grand q (c*t)) - Real.log (grand q t) + (n*t-n*(c*t)) by field_simp; ring,
      Real.exp_add,Real.exp_sub,Real.exp_log (h.total _),Real.exp_log (h.total _),
      Real.exp_sub,Real.exp_natCast_mul,Real.exp_natCast_mul,prob,prob]
  field_simp

lemma chernoff (h : Weights q) (ha : 0 < a) {A : Set ℝ} {r : ℝ}
    (hA : ∀ y ∈ A, r ≤ (1-c)*y - tilt q a t c) :
    event q a t A ≤ Real.exp (-a * r) := by
  have hs := (h.one (c*t)).mul_left (Real.exp (-a * r))
  rw [mul_one] at hs
  refine hasSum_le (fun n => ?_) (h.sum a t A) hs
  rw [part]
  split
  · rename_i hy
    rw [change_activity h ha t c]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (h.prob_nonneg _ _)
    linarith only [mul_le_mul_of_nonneg_left (hA _ hy) ha.le]
  exact mul_nonneg (Real.exp_pos _).le (h.prob_nonneg _ _)

lemma untilt (h : Weights q) (ha : 0 < a) {G A : Set ℝ} {r : ℝ}
    (hA : ∀ y : ℝ, c*y ∈ A → y ∈ G ∧ (1-c)*y - tilt q a t c ≤ r) :
    Real.exp (-a * r) * event q a (c*t) A ≤ event q a t G := by
  refine hasSum_le (fun n => ?_) ((h.sum a (c*t) A).mul_left _) (h.sum a t G)
  have he : shortfall a (c*t) n = c * shortfall a t n := by unfold shortfall; ring
  simp only [part,he]
  split
  · rename_i hy
    obtain ⟨hG,hu⟩ := hA _ hy
    rw [ite_eq_left hG,change_activity h ha t c]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (h.prob_nonneg _ _)
    linarith only [mul_le_mul_of_nonneg_left hu ha.le]
  rw [mul_zero]
  split
  · exact h.prob_nonneg _ _
  exact le_rfl

end
end MayerRatios.Counts
