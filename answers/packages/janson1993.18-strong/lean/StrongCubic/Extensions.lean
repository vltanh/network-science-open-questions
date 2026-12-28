module

public import StrongCubic.Combine

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace StrongCubic


lemma unique_left {U V : Vertices} {h : U ⊆ V} {f f' : Pairing V} {g g' : Pairing U}
    (h1 : Agrees h f g) (h2 : Agrees h f' g') (he : f = f') : g = g' := by
  subst f'
  exact (h1.restrict_eq h1.closed).symm.trans (h2.restrict_eq h1.closed)

/-- Each pairing on a closed set extends by a free injection. See `lem:extend`. -/
theorem extendSum {V U : Vertices} (h : U ⊆ V) :
    (∑ f : Pairing V, charge (Closed f) U) =
      signed U * extCount (splits V) (merges V) (splits U) (merges U) := by
  calc
    _ = ∑ x : Σ g : Pairing U, Extras h g, charge (Closed x.1) U := by
      rw [← sum_filter_of_ne (p := fun f : Pairing V => Closed f U)
        (fun _ _ hg => Classical.byContradiction fun hc => hg (charge_zero hc))]
      symm
      refine sum_bij (fun x _ => combine h x.1 x.2) ?_ ?_ ?_ ?_
      · exact fun x _ => mem_filter.mpr ⟨mem_univ _,(combine_agrees h x.1 x.2).closed⟩
      · rintro ⟨g,e⟩ _ ⟨g',e'⟩ _ he
        have hg := unique_left (combine_agrees h g e) (combine_agrees h g' e') he
        subst g'
        have he' : e = e' := by
          apply Embedding.ext
          intro j
          exact Subtype.ext ((combine_right h g e j).symm.trans
            ((congrArg (fun q : Pairing V => q (inc sdiff_subset true j)) he).trans
              (combine_right h g e' j)))
        subst e'
        rfl
      · intro f hf
        have hc := (mem_filter.mp hf).2
        let g := restrict h f hc
        have ha : Agrees h f g := restrict_agrees h hc
        exact ⟨⟨g,extra h f g ha⟩,mem_univ _,
          (eq_combine h (e := extra h f g ha) ha (fun _ => rfl)).symm⟩
      · exact fun x _ => (combine_agrees h x.1 x.2).charge_eq.symm
    _ = _ := by
      rw [Fintype.sum_sigma,signed,sum_mul]
      refine sum_congr rfl fun g _ => ?_
      change (∑ _ : Extras h g, charge (Closed g) U) = _
      rw [sum_const,card_univ,nsmul_eq_mul,extra_count,mul_comm]

/-- A distinguished strong component leaves an independent signed complement. See `lem:block`. -/
theorem blockSum {V U : Vertices} (h : U ⊆ V) :
    (∑ f : Pairing V, if Source (Closed f) U then charge (Closed f) (V \ U) else 0) =
      strong U * signed (V \ U) := by
  let C := fun f : Pairing V => Closed f U ∧ Closed f (V \ U)
  let b := fun x : Pairing U × Pairing (V \ U) => combine h x.1 (apart h x.1 x.2)
  calc
    _ = ∑ x : Pairing U × Pairing (V \ U),
          if Source (Closed x.1) U then charge (Closed x.2) (V \ U) else 0 := by
      have hg : ∀ f ∈ (univ : Finset (Pairing V)),
          (if Source (Closed f) U then charge (Closed f) (V \ U) else 0) ≠ 0 → C f := by
        intro f _ hf
        split at hf
        · next hs => exact ⟨hs.2.1,Classical.byContradiction fun g => hf (charge_zero g)⟩
        contradiction
      rw [← sum_filter_of_ne hg]
      symm
      refine sum_bij (fun x _ => b x) ?_ ?_ ?_ ?_
      · intro x _
        exact mem_filter.mpr ⟨mem_univ _,(combine_agrees h _ _).closed,
          (apart_agrees h x.1 x.2).closed⟩
      · intro x _ y _ he
        exact Prod.ext (unique_left (combine_agrees h _ _) (combine_agrees h _ _) he)
          (unique_left (apart_agrees h _ _) (apart_agrees h _ _) he)
      · intro f hf
        obtain ⟨hl,hr⟩ := (mem_filter.mp hf).2
        let g := restrict h f hl
        let q := restrict sdiff_subset f hr
        exact ⟨(g,q),mem_univ _,(eq_combine h (g := g) (e := apart h g q)
          (restrict_agrees h hl) (restrict_agrees sdiff_subset hr)).symm⟩
      · intro x _
        have ha : Agrees h (b x) x.1 := combine_agrees h _ _
        have he : Agrees sdiff_subset (b x) x.2 := apart_agrees h _ _
        simp only [ha.source_iff (Subset.refl U),he.charge_eq]
    _ = _ := by
      rw [Fintype.sum_prod_type,strong,signed,sum_mul_sum]
      simp [ite_mul]

end StrongCubic
