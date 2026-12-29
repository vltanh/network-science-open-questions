module

public import DyadScores.Scores

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DyadScores

variable {V : Type}

/-- Adding constants to either vector preserves the centered product. See `lem:offset`. -/
theorem offset {V : Type} [Fintype V] [Nonempty V] (d e : V → ℝ) (a b : ℝ) :
    centered (fun i => d i + a) (fun i => e i + b) = centered d e := by
  have hc : 0 < (Fintype.card V : ℝ) := by positivity
  simp only [centered,add_mul,mul_add,sum_add_distrib,←sum_mul,←mul_sum,sum_const,
    nsmul_eq_mul,card_univ]
  field_simp
  ring

/-- A unit change of one coordinate changes the witness by at most two. See `lem:increment`. -/
theorem step {V : Type} [Fintype V] [Nonempty V] (d e : V → ℝ) (j : V) (s : ℝ)
    (he : ∀ i, |e i| ≤ 1) (hs : |s| ≤ 1) :
    |centered (fun i => d i + if i = j then s else 0) e - centered d e| ≤ 2 := by
  have hc : 0 < (Fintype.card V : ℝ) := by positivity
  have mean : |(∑ i, e i) / (Fintype.card V : ℝ)| ≤ 1 := by
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
    calc
      _ ≤ ∑ i, |e i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : V, (1:ℝ) := sum_le_sum fun i _ => he i
      _ = _ := by simp
  have eq : centered (fun i => d i + if i = j then s else 0) e - centered d e =
      s * (e j - (∑ i, e i) / (Fintype.card V : ℝ)) := by
    simp [centered,add_mul,ite_mul,sum_add_distrib]
    ring
  rw [eq,abs_mul]
  have t : |e j - (∑ i, e i) / (Fintype.card V : ℝ)| ≤ 2 := by
    have hh := abs_le.mp (he j)
    have h' := abs_le.mp mean
    rw [abs_le]
    constructor <;> linarith
  exact (mul_le_mul hs t (abs_nonneg _) zero_le_one).trans (by norm_num)

/-- First and second moments give the witness signal. See `lem:signal`. -/
theorem signal {V : Type} [Fintype V] (d : V → ℝ) (x y gap : ℝ)
    (h : ∑ i, d i = gap * (x - y))
    (hh : ∑ i, d i * d i = gap^2 * (x + y)) :
    centered d d = fit (Fintype.card V) x y gap := by
  unfold centered fit
  rw [h,hh]
  ring

/-- The signal has a lower bound in terms of the smaller partner count. See `thm:floor`. -/
theorem floorBound (m x y gap r : ℝ)
    (hr : 0 ≤ r) (hx : r ≤ x) (hy : r ≤ y)
    (hm : x+y ≤ m) (hp : 0 < m) :
    2 * r * gap^2 ≤ fit m x y gap := by
  unfold fit
  rw [mul_comm (2*r)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [le_sub_comm,div_le_iff₀ hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (show 0 ≤ x+y-2*r from by linarith))
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
    mul_nonneg hr (show 0 ≤ x+y-2*r from by linarith)]

/-- Uniform error prevents false separation and yields recovery with witnesses. See `thm:decision`. -/
theorem decision {V I : Type} (A M : V → V → I → ℝ) (B : V → V → Prop) (b : ℝ)
    (h : ∀ i j k, |A i j k - M i j k| ≤ b)
    (he : ∀ i j, B i j → ∀ k, M i j k = 0) :
    (∀ i j, B i j → matchRows A b i j) ∧
    ((∀ i j, ¬ B i j → ∃ k, 2*b < M i j k) → matchRows A b = B) := by
  have same (i j) (hij : B i j) : matchRows A b i j := by
    intro k
    simpa [he i j hij k] using h i j k
  refine ⟨same,?_⟩
  intro hd
  funext i j
  apply propext
  refine ⟨?_,same i j⟩
  intro hm
  by_contra hn
  obtain ⟨k,hk⟩ := hd i j hn
  have hu := (abs_le.mp (hm k)).2
  have hl := (abs_le.mp (h i j k)).1
  linarith

end DyadScores
