module

public import SparseColours.ChromaticLimit
public import SparseColours.StatisticDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] {m n Γ : ℕ}
variable {D F : Graph V → ℝ}
open Real (sqrt exp)

lemma product_square {A : Type} [Fintype A] (f g : A → ℝ) :
    avg (fun a => f a * g a) ^ 2 ≤ avg (fun a => f a ^ 2) * avg (fun a => g a ^ 2) := by
  unfold avg
  rw [mul_pow,mul_mul_mul_comm,← sq]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

lemma mean_square_cross (D F : Graph V → ℝ) (m : ℕ) :
    draws (fun x => D x * F x) m 0 ^ 2 ≤
      draws (fun x => D x ^ 2) m 0 * draws (fun x => F x ^ 2) m 0 := by
  rw [← last_avg,← last_avg,← last_avg]
  exact product_square _ _

lemma fluct_test (hn : 2 ≤ Fintype.card V) {μ : ℝ} (m : ℕ)
    (h : draws D m 0 = μ)
    (hv : draws (fun x => D x ^ 2) m 0 ≤ μ^2 + 8 / Fintype.card V)
    (F : Graph V → ℝ) :
    (draws (fun x => D x * F x) m 0 - μ*draws F m 0)^2 ≤
      (8 / Fintype.card V) * draws (fun x => F x ^ 2) m 0 := by
  have := pair_nonempty hn
  have hh := mean_square_cross (fun x => D x - μ) F m
  simp only [sub_mul,draws_sub,draws_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (draws_nonneg (fun _ => sq_nonneg _) _ _))
  have he (x : Graph V) : (D x - μ)^2 = D x ^ 2 - (2*μ)*D x + μ^2 := by ring
  simp only [he,draws_add,draws_sub,draws_mul,draws_const,h]
  linarith only [hv]

lemma fluct_transfer (hn : 2 ≤ Fintype.card V) (m : ℕ)
    (h : ∀ x (e : Pair V), degree (incident e.val.1) x = 0 → F (e ::ₘ x) = F x) :
    Fintype.card V * (decay V ^ m * (draws F m 0 - draws F (m+1) 0))^2 ≤
      16 * (draws (fun x => F x ^ 2) m 0 + draws (fun x => F x ^ 2) (m+1) 0) := by
  have hv := (share_second hn m).trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (by norm_num : (2:ℝ) ≤ 8) (by positivity)))
  have h₁ := fluct_test hn m (share_first hn m) hv F
  have h₂ := fluct_test hn (m+1) (leafShare_first hn m) (leafShare_second hn m) F
  rw [leaf_transport hn m h] at h₂
  have hp := cast_pos hn
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at h₁ h₂
  let a := draws (fun x => emptyShare x * F x) m 0
  let b := decay V ^ m * draws F m 0
  let c := decay V ^ m * draws F (m+1) 0
  have hh := mul_nonneg hp.le (sq_nonneg (2*a-b-c))
  unfold a b c at hh
  linarith only [h₁,h₂,hh]

def onSimple (F : Graph V → ℝ) (x : Graph V) := if (x.map key).Nodup then F x else 0

lemma distinct_test (hm : m ≤ lengthAll V) (F : Graph V → ℝ) :
    draws (onSimple F) m 0 = proportion V m * avg (fun ω : Fresh V m => F (edgeBag ω)) := by
  have hh (ω : Fin m → Pair V) : onSimple F (lastGraph 0 ω) =
      if Function.Injective (fun i => key (ω i)) then F (lastGraph 0 ω) else 0 := by
    simp only [onSimple,last_distinct]
  have hs : (∑ ω : Fin m → Pair V, onSimple F (lastGraph 0 ω)) =
      ∑ ω : Fresh V m, F (edgeBag ω) := by
    simp only [hh]
    rw [← sum_filter]
    simp only [last_list,add_zero,edgeBag]
    exact sum_subtype _ (by intro x; exact mem_filter.trans (and_iff_right (mem_univ _))) _
  rw [← last_avg,avg,hs,proportion,avg]
  have ha : 0 < (Fintype.card (Fresh V m):ℝ) := allowed_pos hm
  unfold allowed words
  field_simp

end SparseColours.Occ
