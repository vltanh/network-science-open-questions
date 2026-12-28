module

public import StrongCubic.Count

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace StrongCubic


lemma feasible {V : Vertices} (f : Pairing V) : merges V ≤ splits V := by
  have h := Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_coe,Fintype.card_coe,head_count,tail_count] at h
  omega

lemma off_diagonal {V U : Vertices} (h : U ⊆ V)
    (hb : splits V = merges V) (hne : splits U ≠ merges U) :
    strong U * signed (V \ U) = 0 := by
  by_cases hm : splits U < merges U
  · have he : strong U = 0 := sum_eq_zero (fun f _ => False.elim (hm.not_ge (feasible f)))
    rw [he,zero_mul]
  · have hs : merges U ≤ merges V := card_le_card (filter_subset_filter _ h)
    have ht : splits U ≤ splits V := card_le_card (filter_subset_filter _ h)
    have hi : splits (V \ U) < merges (V \ U) := by
      change (species false _).card < (species true _).card
      rw [count_sdiff h,count_sdiff h]
      simp only [splits,merges] at hb hm hne hs ht
      omega
    have he : signed (V \ U) = 0 := sum_eq_zero (fun f _ => False.elim (hi.not_ge (feasible f)))
    rw [he,mul_zero]

/-- Balanced type counts force the marked component and complement to balance. See `thm:diagonal`. -/
theorem diagonal (V : Vertices) {r : ℕ} (hu : splits V = r) (hv : merges V = r) :
    -(r : ℤ) * table r r =
      ∑ u ∈ range (r+1), ways r r u u * u * count u u * table (r-u) (r-u) := by
  let g := fun u v : ℕ =>
    if u = v then (2 : ℤ) * u * count u u * table (r-u) (r-u) else 0
  have H := blockRow V
  have he : ∀ U ∈ V.powerset, (U.card : ℤ) * strong U * signed (V \ U) =
      g (splits U) (merges U) := by
    intro U h
    have hs := mem_powerset.mp h
    unfold g
    split
    · next hq =>
      have hx : splits (V \ U) = r - splits U := by
        rw [← hu]
        exact count_sdiff hs false
      have hy : merges (V \ U) = r - splits U := by
        rw [← hv,hq]
        exact count_sdiff hs true
      rw [card_labels U,strongCounts,signedCounts,hx,hy,← hq,Nat.cast_add]
      ring
    · next hq =>
      rw [mul_assoc,off_diagonal hs (hu.trans hv.symm) hq,mul_zero]
  rw [sum_congr rfl he,groupLabels,card_labels V,signedCounts,hu,hv,Nat.cast_add] at H
  have eq : (∑ u ∈ range (r+1), ∑ v ∈ range (r+1), ways r r u v * g u v) =
      2 * ∑ u ∈ range (r+1), ways r r u u * u * count u u * table (r-u) (r-u) := by
    rw [mul_sum]
    refine sum_congr rfl fun u h => ?_
    rw [sum_eq_single_of_mem u h (fun v _ hv' => by simp [g,Ne.symm hv'])]
    simp only [g,ite_true]
    ring
  rw [eq] at H
  linarith only [H]

end StrongCubic
