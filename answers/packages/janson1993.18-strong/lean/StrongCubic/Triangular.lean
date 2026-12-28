module

public import StrongCubic.Rows

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace StrongCubic


lemma proper_terms (V : Vertices) (f : Vertices → ℤ) (g : ℕ → ℕ → ℤ)
    (h : ∀ U ⊆ V, U.card < V.card → f U = g (splits U) (merges U)) :
    (∑ U ∈ V.powerset, f U) =
      (∑ u ∈ range (splits V + 1), ∑ v ∈ range (merges V + 1),
        if u+v < splits V+merges V then ways (splits V) (merges V) u v * g u v else 0)
        + f V := by
  let p := fun u v => if u+v < splits V+merges V then g u v else 0
  suffices hs : (∑ U ∈ V.powerset, f U) =
      (∑ U ∈ V.powerset, p (splits U) (merges U)) + f V by
    rw [hs,groupLabels]
    simp only [p,mul_ite,mul_zero]
  have hv : V ∈ V.powerset := mem_powerset.mpr (Subset.refl _)
  rw [← sum_erase_add _ f hv,← sum_erase_add _
    (fun U => p (splits U) (merges U)) hv]
  have he : p (splits V) (merges V) = 0 := by simp [p]
  rw [he,add_zero]
  congr 1
  refine sum_congr rfl fun U hu => ?_
  have hh := mem_powerset.mp (mem_erase.mp hu).2
  have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hh,(mem_erase.mp hu).1⟩)
  have ht := hl
  rw [card_labels U,card_labels V] at ht
  exact (h U hh hl).trans (ite_eq_left ht).symm

lemma signed_empty : signed ∅ = 1 := by
  have h : ∀ f : Pairing ∅, charge (Closed f) ∅ = 1 := by
    intro f
    have he : atoms (Closed f) ∅ = ∅ := by
      ext U
      rw [mem_atoms]
      exact iff_of_false (fun hh => not_nonempty_empty (hh.2.1.mono hh.1))
        (notMem_empty _)
    simp [charge,he]
  unfold signed
  simp_rw [h]
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_coe]
  simp [heads,slots,species]

lemma strong_empty : strong ∅ = 0 := by
  simp [strong,Source]

lemma signed_iter (k : ℕ) (V : Vertices) (hk : V.card < k) :
    signed V = signedStep k (splits V) (merges V) := by
  induction k generalizing V with
  | zero => omega
  | succ k ih =>
    simp only [signedStep,← card_labels V]
    split
    · next hv => rw [card_eq_zero.mp hv, signed_empty]
    next hv =>
    have H := sourceRow V (card_pos.mp (Nat.pos_of_ne_zero hv))
    let a := splits V
    let b := merges V
    have hi : ∀ U ⊆ V, U.card < V.card →
        signed U * extCount a b (splits U) (merges U) =
          signedStep k (splits U) (merges U) * extCount a b (splits U) (merges U) := by
      intro U _ hu
      rw [ih U (by omega)]
    rw [proper_terms V _ (fun u v => signedStep k u v * extCount a b u v) hi] at H
    have he : extCount a b a b = 1 := by simp [extCount]
    change _ + signed V * extCount a b a b = 0 at H
    rw [he,mul_one] at H
    simp only [mul_assoc,card_labels V]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans H)

/-- The first table computes the total signed weight. See `thm:signed`. -/
theorem signedCounts (V : Vertices) : signed V = table (splits V) (merges V) := by
  exact signed_iter _ _ (by rw [card_labels]; omega)

end StrongCubic
