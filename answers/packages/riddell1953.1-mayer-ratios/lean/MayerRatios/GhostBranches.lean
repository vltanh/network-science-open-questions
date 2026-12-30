module

public import MayerRatios.GhostPattern
public import MayerRatios.GhostBranch
public import MayerRatios.GhostTranspose

@[expose] public section

namespace MayerRatios.Ghost

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f g : Space d → ℝ}

structure Family (f g : Space d → ℝ) where
  A : ∀ N, Tree (Fin N) → ℕ × ℕ → ℝ
  nonneg : ∀ N t b, 0 ≤ A N t b
  support : ∀ N t b, ¬valid N #t.leaves b → A N t b = 0
  expand : ∀ N t n, face t f g n = ∑ b ∈ box N, A N t b * block b n

lemma family_exists (hf : Repulsive f) (hg : Gate g) : Nonempty (Family f g) := by
  choose p hp hp' using fun N (t : Tree (Fin N)) => pattern hf hg t
  choose F hF hs hex using fun N (t : Tree (Fin N)) (E : Finset (Fin N × Fin N)) => branch t E
  simp only [Fintype.card_fin] at hs hex
  refine ⟨fun N t b => ∑ E, p N t E * F N t E b,?_,?_,?_⟩
  · exact fun N t b => sum_nonneg fun E _ => mul_nonneg (hp N t E) (hF N t E b)
  · intro N t b h
    exact sum_eq_zero fun E _ => by rw [hs N t E b h,mul_zero]
  · intro N t n
    rw [hp']
    simp only [hex,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]

lemma block_nonneg (b : ℕ × ℕ) (n : ℕ) : 0 ≤ block b n := by
  rw [block]
  split <;> positivity

lemma term_exponent (t : ℝ) (b : ℕ × ℕ) (n : ℕ) :
    t^b.1 * weight t b.1 b.2 n = t^n * block b n := by
  rw [weight,block]
  by_cases h : b.1 ≤ n
  · rw [ite_eq_left h,ite_eq_left h,mul_left_comm,mul_comm (t^n),← pow_add,
      Nat.add_sub_of_le h]
  simp [h]

namespace Family

variable (F : Family f g)

def coeff (t : ℝ) (N : ℕ) (b : ℕ × ℕ) :=
  prefactor N * t^b.1 * ∑ T, F.A N T b

lemma coeff_pos {t : ℝ} (ht : 0 < t) (N : ℕ) (b : ℕ × ℕ) : 0 ≤ F.coeff t N b := by
  exact mul_nonneg (by unfold prefactor; positivity) (sum_nonneg fun T _ => F.nonneg N T b)

lemma coeff_zero (t : ℝ) (N : ℕ) (b : ℕ × ℕ)
    (h : N < b.1 + b.2 ∨ b.1 + 1 < b.2) : F.coeff t N b = 0 := by
  unfold coeff
  rw [sum_eq_zero (fun T _ => F.support N T b (by unfold valid; omega)),mul_zero]

lemma outside (t : ℝ) (N n : ℕ) (b : ℕ × ℕ) (h : b ∉ box N) :
    term t (F.coeff t N) n b = 0 := by
  simp only [box,mem_product,mem_range] at h
  rw [term,F.coeff_zero t N b (by omega),zero_mul]

lemma finite (t : ℝ) (N n : ℕ) : Summable (term t (F.coeff t N) n) :=
  summable_of_ne_finset_zero (F.outside t N n)

lemma degree (t : ℝ) (N n : ℕ) (b : ℕ × ℕ) :
    term t (F.coeff t N) n b =
      prefactor N * t^n * ∑ T, F.A N T b * block b n := by
  rw [term,coeff,←sum_mul,←mul_assoc]
  linear_combination (prefactor N * ∑ T, F.A N T b) * term_exponent t b n

lemma total (t : ℝ) (N n : ℕ) :
    row t (F.coeff t N) n = prefactor N * t^n * ∑ T : Tree (Fin N), face T f g n := by
  rw [row,tsum_eq_sum (F.outside t N n)]
  simp only [degree,expand F N,←mul_sum]
  rw [sum_comm]

end Family

end
end MayerRatios.Ghost
