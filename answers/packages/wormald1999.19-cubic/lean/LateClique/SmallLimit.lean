module

public import LateClique.SmallDefs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Filter Topology

lemma small_product (k j : ℕ) :
    smallProb k j = ∏ i ∈ range k, ((2*i+1:ℕ):ℝ) / ((2*j+2*i+1:ℕ):ℝ) := by
  let f (i : ℕ) := ((2*i+1:ℕ):ℝ)
  have hf : ∀ i, 0 < f i := by intro; unfold f; positivity
  have h : (∏ i ∈ range k, f i) * (∏ i ∈ range j, f (k+i)) =
      (∏ i ∈ range j, f i) * (∏ i ∈ range k, f (j+i)) := by
    rw [← prod_range_add,← prod_range_add,Nat.add_comm]
  have hr (i) : 2*i+1+2*k = 2*(k+i)+1 := by omega
  have hl (i) : 2*j+2*i+1 = 2*(j+i)+1 := by omega
  simp only [smallProb,prod_div_distrib,hl,hr]
  exact (div_eq_div_iff (ne_of_gt (prod_pos (fun _ _ => hf _)))
    (ne_of_gt (prod_pos (fun _ _ => hf _)))).mpr h.symm

lemma small_step (k j : ℕ) :
    smallProb k (j+1) * (2*(j:ℝ)+1+2*k) = smallProb k j * (2*(j:ℝ)+1) := by
  rw [smallProb,prod_range_succ,← smallProb,mul_assoc]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity)]

/-- Scaled limit of the deficient clique product. See `cor:smalllimit`. -/
theorem smallLimit (k : ℕ) :
    Filter.Tendsto (fun j : ℕ => ((2*j:ℕ):ℝ)^k * smallProb k j)
      Filter.atTop (nhds (∏ i ∈ range k, ((2*i+1:ℕ):ℝ))) := by
  let a (i : ℕ) := ((2*i+1:ℕ):ℝ)
  let f (i j : ℕ) := ((2*j:ℕ):ℝ) * (a i / ((2*j+2*i+1:ℕ):ℝ))
  have hi (i : ℕ) : Tendsto (f i) atTop (𝓝 (a i)) := by
    have h : Tendsto (fun j : ℕ => ((2*j+2*i+1:ℕ):ℝ)) atTop atTop := by
      apply tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ)) _ tendsto_natCast_atTop_atTop
      intro j
      exact_mod_cast (by omega : j ≤ 2*j+2*i+1)
    have h1 := tendsto_const_nhds (x := a i) (f := atTop (α := ℕ))
    have ht := h1.sub (h.const_div_atTop (a i * a i))
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards with j
    simp only [f,a]
    field_simp
    push_cast
    ring
  have h := tendsto_finsetProd (f := f) (a := a) (range k) (fun i _ => hi i)
  simpa only [f,prod_mul_distrib,prod_const,card_range,small_product] using h

end LateClique
