module

public import CubeWalk.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubeWalk

/-- Charge one representative per endpoint to the full nonnegative loss. See `lem:sphere`. -/
theorem sphere {G W : Type} [Fintype W] (k : G → ℝ) (p : W → G)
    (S : Finset G) (H : ℝ) (hk : ∀ g, k g ≤ 1) (hp : S ⊆ univ.image p)
    (h : ∑ w, (1 - k (p w)) ≤ Fintype.card W * H) :
    volume (#S) (Fintype.card W) H ≤ ∑ g ∈ S, k g ^ 2 := by
  have hsum : ∑ g ∈ S, (1 - k g) ≤ (Fintype.card W : ℝ) * H := by
    apply le_trans _ h
    have mem : ∀ w ∈ univ, p w ∈ univ.image p :=
      fun w hw => mem_image_of_mem p hw
    rw [← sum_fiberwise_of_maps_to' mem (fun g => 1 - k g)]
    apply le_trans (sum_le_sum_of_subset_of_nonneg hp
      (fun g _ _ => sub_nonneg.mpr (hk g)))
    apply sum_le_sum
    intro g hg
    obtain ⟨w, hw, he⟩ := mem_image.mp hg
    apply single_le_sum (f := fun _ => 1 - k g)
      (fun _ _ => sub_nonneg.mpr (hk g))
    exact mem_filter.mpr ⟨hw, he⟩
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hsum
  have bound : max 0 ((#S : ℝ) - Fintype.card W * H) ≤ |∑ g ∈ S, k g| :=
    max_le (abs_nonneg _) (le_trans (by linarith) (le_abs_self _))
  have bsq := (sq_le_sq₀ (le_max_left _ _) (abs_nonneg _)).mpr bound
  rw [sq_abs] at bsq
  have cs : (∑ g ∈ S, k g)^2 ≤ (∑ g ∈ S, k g ^ 2) * #S := by
    simpa using sum_mul_sq_le_sq_mul_sq S k (fun _ => (1 : ℝ))
  unfold volume
  by_cases empty : #S = 0
  · simpa [empty] using (show 0 ≤ ∑ g ∈ S, k g ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < #S)).mpr
  exact bsq.trans cs

/-- Sum the inverse rank bound across disjoint spheres. See `thm:profile`. -/
theorem profile {G I : Type} [Fintype G] [Fintype I] (k : G → ℝ)
    (S : I → Finset G) (W : I → Type) [∀ i, Fintype (W i)] (p : ∀ i, W i → G)
    (H : I → ℝ) (m : ℝ) (hm : 0 ≤ m) (hk : ∀ g, k g ≤ 1)
    (ht : m * ∑ g, k g ^ 2 = Fintype.card G)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hp : ∀ i, S i ⊆ univ.image (p i))
    (h : ∀ i, ∑ w, (1 - k (p i w)) ≤ Fintype.card (W i) * H i) :
    m * ∑ i, volume (#(S i)) (Fintype.card (W i)) (H i) ≤ Fintype.card G := by
  have hpart : (↑(univ : Finset I) : Set I).PairwiseDisjoint S :=
    fun i _ j _ hij => hd i j hij
  have total : ∑ i, volume (#(S i)) (Fintype.card (W i)) (H i) ≤ ∑ g, k g ^ 2 := by
    apply le_trans (sum_le_sum fun i _ => sphere k (p i) (S i) (H i) hk (hp i) (h i))
    rw [← sum_biUnion hpart]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left total hm).trans ht.le

end CubeWalk
