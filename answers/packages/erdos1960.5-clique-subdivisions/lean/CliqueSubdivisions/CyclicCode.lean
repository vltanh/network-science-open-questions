module

public import CliqueSubdivisions.CyclicRoots
public import CliqueSubdivisions.ForestNormalizer

@[expose] public section

namespace CliqueSubdivisions.Cyclic

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Simplicity Forest

variable {n : ℕ} {C A V : Finset (Fin n)} {S : EdgeSet n} {w : ℝ}
    {W Y : Finset (EdgeSet n)}

/-- Count rooted exteriors by all parent maps, retaining the weight of the remaining graph. -/
lemma rooted_mass (hw : 0 ≤ w) (hd : Disjoint C A) (h : ∀ S ∈ W, Rooted C A S)
    (hy : ∀ S ∈ W, within Aᶜ S ∈ Y) :
    mass W w ≤ ((C.card:ℝ) + A.card)^A.card * w^A.card * mass Y w := by
  let T := univ.image (links A C)
  have ht : (T.card:ℝ) ≤ ((C.card:ℝ) + A.card)^A.card := by
    have he := card_image_le (s := univ) (f := links A C)
    rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,card_union_of_disjoint hd] at he
    exact_mod_cast he
  calc
    _ ≤ ∑ p ∈ T ×ˢ Y, w^A.card * w^p.2.card := by
      refine sum_le_sum_of_injOn (fun S => (outside Aᶜ S,within Aᶜ S)) ?_ ?_ ?_ ?_
      · intro S _ U _ he
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
        exact (split_graph Aᶜ S).symm.trans (by rw [h₁,h₂,split_graph])
      · intro p hp
        obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
        obtain ⟨f,hf⟩ := (h _ hS).points
        exact mem_product.mpr ⟨mem_image.mpr ⟨f,mem_univ _,hf.code.symm⟩,hy _ hS⟩
      · intro S hS
        obtain ⟨f,hf⟩ := (h _ hS).points
        have hc : S.card = A.card + (within Aᶜ S).card := by
          have he := congrArg card (split_graph Aᶜ S)
          have hd : Disjoint (within Aᶜ S) (outside Aᶜ S) :=
            disjoint_filter_filter_not _ _ _
          rw [card_union_of_disjoint hd,hf.code,hf.card] at he
          exact he.symm.trans (Nat.add_comm _ _)
        exact (congrArg (w^·) hc).le.trans (pow_add _ _ _).le
      intro p _ _
      positivity
    _ = (T.card:ℝ) * w^A.card * mass Y w := by
      rw [sum_product]
      simp only [← mul_sum,sum_const,nsmul_eq_mul,mass,mul_assoc]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht (by positivity)) (mass_nonneg hw _)

lemma within_full (V : Finset (Fin n)) :
    (within V univ).card = V.card.choose 2 := by
  rw [← card_powersetCard]
  apply card_bij (fun e _ => ends e)
  · intro e he
    exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2,ends_card _⟩
  · intro e _ d _ h
    exact ends_inj n h
  intro U hU
  obtain ⟨hU,he⟩ := mem_powersetCard.mp hU
  let u : ↥((univ : Finset (Fin n)).powersetCard 2) :=
    ⟨U,mem_powersetCard.mpr ⟨subset_univ _,he⟩⟩
  have hh : ends ((edgeLabels n).symm u) = U := congrArg Subtype.val ((edgeLabels n).apply_symm_apply u)
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,hh.symm ▸ hU⟩,hh⟩

lemma all_mass (V : Finset (Fin n)) (w : ℝ) :
    mass (within V univ).powerset w = (1+w)^(V.card.choose 2) := by
  have h := prod_one_add (s := within V univ) (f := fun _ => w)
  simpa only [prod_const,within_full,mass] using h.symm

lemma root_prob (hw : 0 < w) (u : Fin n) (hu : u ∉ A) :
    prob (independent (w/(1+w))) (Rooted {u} A) ≤
      normalizer n w * (((A.card:ℝ) + 1)^A.card * w^A.card *
        (1+w)^((n-A.card).choose 2)) := by
  let W := univ.filter (Rooted {u} A)
  let Y := (within Aᶜ univ).powerset
  have hy (S : EdgeSet n) (_ : S ∈ W) : within Aᶜ S ∈ Y :=
    mem_powerset.mpr (fun _ he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)
  have h := rooted_mass hw.le (show Disjoint {u} A by simpa using hu)
    (W := W) (fun _ hm => (mem_filter.mp hm).2) hy
  rw [card_singleton,Nat.cast_one,add_comm (1:ℝ),show mass Y w =
    (1+w)^((n-A.card).choose 2) by unfold Y;rw [all_mass,card_compl,Fintype.card_fin]] at h
  rw [prob,← sum_filter]
  simp_rw [independent_eq hw]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le

end

end CliqueSubdivisions.Cyclic
