module

public import StrongCubic.Extensions

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace StrongCubic


/-- Summing the cancellation identity gives the signed count equation. See `prop:source`. -/
theorem sourceRow (V : Vertices) (h : V.Nonempty) :
    (∑ U ∈ V.powerset, signed U *
      extCount (splits V) (merges V) (splits U) (merges U)) = 0 := by
  have hs : (∑ f : Pairing V, ∑ U ∈ V.powerset, charge (Closed f) U) = 0 :=
    sum_eq_zero (fun f _ => cancellation f h)
  rw [sum_comm] at hs
  exact (sum_congr rfl fun _ hu => (extendSum (mem_powerset.mp hu)).symm).trans hs

/-- Summing over the possible components of a marked vertex. See `prop:block`. -/
theorem blockRow (V : Vertices) :
    -(V.card : ℤ) * signed V =
    ∑ U ∈ V.powerset, (U.card : ℤ) * strong U * signed (V \ U) := by
  conv_lhs => unfold signed
  rw [mul_sum]
  simp_rw [marked]
  rw [sum_comm]
  refine sum_congr rfl fun U hu => ?_
  rw [mul_assoc,← blockSum (mem_powerset.mp hu),mul_sum]
  simp only [mul_ite,mul_zero]

lemma split_labels (V : Vertices) (g : ℕ → ℕ → ℤ) :
    (∑ U ∈ V.powerset, g (splits U) (merges U)) =
      ∑ X ∈ (species false V).powerset, ∑ Y ∈ (species true V).powerset, g X.card Y.card := by
  let F := (species false V).powerset ×ˢ (species true V).powerset
  have he : (∑ U ∈ V.powerset, g (splits U) (merges U)) =
      ∑ p ∈ F, g p.1.card p.2.card := by
    refine sum_bij (fun U _ => (species false U,species true U)) ?_ ?_ ?_ (by intros; rfl)
    · intro U hu
      have h := mem_powerset.mp hu
      exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset_filter _ h),
        mem_powerset.mpr (filter_subset_filter _ h)⟩
    · intro U _ W _ eq
      obtain ⟨e,g'⟩ := Prod.mk.inj eq
      exact (labels_union U).symm.trans ((congrArg₂ (fun a b : Vertices => a ∪ b) e g').trans (labels_union W))
    · rintro ⟨X,Y⟩ hp
      have hX : X ⊆ species false V := mem_powerset.mp (mem_product.mp hp).1
      have hY : Y ⊆ species true V := mem_powerset.mp (mem_product.mp hp).2
      refine ⟨X ∪ Y,mem_powerset.mpr (union_subset
        (Subset.trans hX (filter_subset _ _)) (Subset.trans hY (filter_subset _ _))),?_⟩
      apply Prod.ext
      · ext v
        simp only [mem_species,mem_union]
        constructor
        · rintro ⟨hx|hy,hc⟩
          · exact hx
          · exact False.elim (Bool.false_ne_true (hc.symm.trans (mem_species.mp (hY hy)).2))
        · exact fun hx => ⟨Or.inl hx,(mem_species.mp (hX hx)).2⟩
      · ext v
        simp only [mem_species,mem_union]
        constructor
        · rintro ⟨hx|hy,hc⟩
          · exact False.elim (Bool.false_ne_true ((mem_species.mp (hX hx)).2.symm.trans hc))
          · exact hy
        · exact fun hy => ⟨Or.inr hy,(mem_species.mp (hY hy)).2⟩
  rw [he]
  exact sum_product _ _ _

/-- Grouping by the numbers of labels of each type. See `lem:labels`. -/
theorem groupLabels (V : Vertices) (g : ℕ → ℕ → ℤ) :
    (∑ U ∈ V.powerset, g (splits U) (merges U)) =
      ∑ u ∈ range (splits V+1), ∑ v ∈ range (merges V+1),
        ways (splits V) (merges V) u v * g u v := by
  rw [split_labels,sum_powerset_apply_card
    (fun u => ∑ Y ∈ (species true V).powerset, g u Y.card)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_powerset_apply_card (g u),nsmul_eq_mul,mul_sum]
  simp only [nsmul_eq_mul,ways,mul_assoc]

end StrongCubic
