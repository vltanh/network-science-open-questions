module

public import MayerRatios.DiffDefs
public import MayerRatios.AngularSeries

@[expose] public section

namespace MayerRatios.Difference

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {t h A B : ℝ} {n l : ℕ} {a : ℕ × ℕ → ℝ} {v : ℕ → ℝ}

/-- Contribution at order i of the terms classified as exceptional at n. -/
def lost (t h : ℝ) (a : ℕ × ℕ → ℝ) (n i : ℕ) :=
  ∑' b, if central t h n b then 0 else term t a i b

lemma lost_sum (ht : 0 < t) (ha : ∀ b, 0 ≤ a b) (hv : ∀ i, HasSum (term t a i) (v i))
    (h : ℝ) (n i : ℕ) :
    HasSum (fun b => if central t h n b then 0 else term t a i b) (lost t h a n i) := by
  refine (Summable.of_nonneg_of_le ?_ ?_ (hv i).summable).hasSum
  · exact fun b => ite_nonneg le_rfl (Angular.nonneg ht ha i b)
  · intro b
    split
    · exact Angular.nonneg ht ha i b
    exact le_rfl

def kept (t h : ℝ) (a : ℕ × ℕ → ℝ) (n : ℕ) (b : ℕ × ℕ) :=
  if central t h n b then a b else 0

lemma kept_sum (ht : 0 < t) (ha : ∀ b, 0 ≤ a b) (hv : ∀ i, HasSum (term t a i) (v i))
    (h : ℝ) (n i : ℕ) :
    HasSum (term t (kept t h a n) i) ((v - lost t h a n) i) := by
  refine ((hv i).sub (lost_sum ht ha hv h n i)).congr_fun fun b => ?_
  by_cases hb : central t h n b <;> simp [term,kept,hb]

lemma weight_sum (t : ℝ) {u : ℕ → ℝ} (hs : ∀ i, HasSum (term t a i) (u i)) (l i : ℕ) :
    HasSum (fun b : ℕ × ℕ => a b * difference l (weight t b.1 b.2) i)
      (difference l u i) := by
  induction l generalizing i with
  | zero => exact hs i
  | succ l ih =>
    rw [difference]
    exact ((ih (i+1)).sub (ih i)).congr_fun fun b => by rw [difference,mul_sub]

lemma additive (v u : ℕ → ℝ) (l i : ℕ) :
    difference l v i = difference l (v-u) i + difference l u i := by
  induction l generalizing i with
  | zero => simp [difference]
  | succ l ih =>
    simp only [difference]
    linarith only [ih i,ih (i+1)]

lemma spread {u : ℕ → ℝ} (h : ∀ i, n ≤ i → i ≤ n+l → |u i| ≤ B) :
    |difference l u n| ≤ 2^l * B := by
  induction l generalizing n with
  | zero => simpa [difference] using h n le_rfl (by omega)
  | succ l ih =>
    rw [difference,pow_succ]
    have a := ih (n := n+1) fun i hi he => h i (by omega) (by omega)
    have b := ih (n := n) fun i hi he => h i hi (by omega)
    exact (abs_sub _ _).trans (by linarith only [a,b])

lemma combine (ht : 0 < t) (ha : ∀ b, 0 ≤ a b) (hv : ∀ i, HasSum (term t a i) (v i))
    (hA : 0 ≤ A)
    (good : ∀ k m : ℕ, central t h n (k,m) →
      |difference l (weight t k m) n| ≤ A * weight t k m n)
    (bad : ∀ i, n ≤ i → i ≤ n+l → |lost t h a n i| ≤ B) :
    |difference l v n| ≤ A * v n + 2^l * B := by
  have hs := weight_sum t (kept_sum ht ha hv h n) l n
  have hu (b : ℕ × ℕ) :
      |kept t h a n b * difference l (weight t b.1 b.2) n| ≤ A * term t a n b := by
    by_cases hb : central t h n b
    · rw [kept,ite_eq_left hb,abs_mul,abs_of_nonneg (ha b),term,mul_left_comm A]
      exact mul_le_mul_of_nonneg_left (good b.1 b.2 hb) (ha b)
    rw [kept,ite_eq_right hb,zero_mul,abs_zero]
    exact mul_nonneg hA (Angular.nonneg ht ha _ _)
  rw [additive v (lost t h a n)]
  refine (abs_add_le _ _).trans (add_le_add ?_ (spread bad))
  exact abs_le.mpr ⟨hasSum_le (fun b => (abs_le.mp (hu b)).1) ((hv n).mul_left A).neg hs,
    hasSum_le (fun b => (abs_le.mp (hu b)).2) hs ((hv n).mul_left A)⟩

end
end MayerRatios.Difference
