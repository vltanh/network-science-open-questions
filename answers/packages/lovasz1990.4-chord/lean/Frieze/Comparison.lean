module

public import Frieze.Forms

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Frieze

variable {X I : Type}

private theorem dual (n : ℕ) (x y : Vec) (a : ℝ) :
    2*a*prodSum n x y ≤ mass2 n x + a^2 * mass2 n y := by
  unfold prodSum mass2
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (x i-a*y i)]

/-- The extremal path factors bound the adjacent energy of a centered chord. See `thm:chord`. -/
theorem chord {n : ℕ} {c : ℝ} {w : Vec} (hw : Ground n c w)
    (hc : 0 ≤ c) (hc' : c < 2) (x y : Vec) (h : ∀ i ≤ n, x i = bd n y i) :
    (2-c) * mass2 (n+1) x ≤ mass2 n (jump x) ∧
    mass2 n (jump x) ≤ (2+c) * mass2 (n+1) x := by
  have p : prodSum n (jump x) y = mass2 (n+1) x := by
    rw [← parts]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [← h i hi', pow_two]
  have u : mass2 (n+1) (bd n y) = mass2 (n+1) x := by
    refine sum_congr rfl fun i hi => ?_
    rw [← h i (Nat.le_of_lt_succ (mem_range.mp hi))]
  constructor
  · have d := dual n (jump x) y (2-c)
    rw [p] at d
    have g := (dirichlet hw y).1
    rw [u] at g
    linarith [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr hc'.le)]
  · have q : prodSum (n+1) (bd n (jump x)) x = mass2 n (jump x) := by
      calc
        _ = prodSum (n+1) x (bd n (jump x)) :=
          sum_congr rfl fun i _ => mul_comm _ _
        _ = _ := by rw [parts]; simp only [prodSum, mass2, pow_two]
    have d := dual (n+1) (bd n (jump x)) x (2+c)
    rw [q] at d
    apply le_of_mul_le_mul_left _ (show 0 < 2+c by linarith)
    linarith [(dirichlet hw (jump x)).2]

/-- Sum over coordinate chords with a common comparison constant. See `lem:aggregate`. -/
theorem aggregate {I : Type} [Fintype I] (n : I → ℕ) (x y w : I → Vec)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 2) (hw : ∀ i, Ground (n i) c (w i))
    (h : ∀ i j, j ≤ n i → x i j = bd (n i) (y i) j) :
    (2-c) * (∑ i, mass2 (n i+1) (x i)) ≤ ∑ i, mass2 (n i) (jump (x i)) ∧
    (∑ i, mass2 (n i) (jump (x i))) ≤ (2+c) * (∑ i, mass2 (n i+1) (x i)) := by
  rw [mul_sum, mul_sum]
  exact ⟨sum_le_sum fun i _ => (chord (hw i) hc hc' (x i) (y i) (h i)).1,
    sum_le_sum fun i _ => (chord (hw i) hc hc' (x i) (y i) (h i)).2⟩

/-- The two form inequalities pass to the minimizing Rayleigh quotients. See `thm:comparison`. -/
theorem comparison {X : Type} {V A F : X → ℝ} {a b c : ℝ}
    (ha : IsGap V A a) (hb : IsGap V F b) (hc' : c < 2)
    (h : ∀ f, (2-c) * F f ≤ 4 * A f ∧ 4 * A f ≤ (2+c) * F f) :
    (2-c) * b ≤ 4 * a ∧ 4 * a ≤ (2+c) * b := by
  constructor
  · obtain ⟨f,hf,eq⟩ := ha.2
    apply le_of_mul_le_mul_right _ hf
    rw [mul_assoc, mul_assoc 4, ← eq]
    exact (mul_le_mul_of_nonneg_left (hb.1 f) (sub_nonneg.mpr hc'.le)).trans (h f).1
  · obtain ⟨f,hf,eq⟩ := hb.2
    apply le_of_mul_le_mul_right _ hf
    rw [mul_assoc, mul_assoc (2+c), ← eq]
    exact (mul_le_mul_of_nonneg_left (ha.1 f) (by norm_num : (0:ℝ) ≤ 4)).trans (h f).2

end Frieze
