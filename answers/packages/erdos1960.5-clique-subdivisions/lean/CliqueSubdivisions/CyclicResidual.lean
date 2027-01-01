module

public import CliqueSubdivisions.CyclicCode

@[expose] public section

namespace CliqueSubdivisions.Cyclic

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Simplicity Forest

variable {n m : ℕ} {C A V : Finset (Fin n)} {S : EdgeSet n} {w : ℝ}

lemma within_nested (hv : V ⊆ A) (S : EdgeSet n) :
    within V (within A S) = within V S := by
  ext e
  simp only [within,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hv⟩,h.2⟩⟩

lemma within_free (hV : V ⊆ (verts S)ᶜ) : within V S ∈ forests V ∅ := by
  refine mem_forests.mpr ⟨fun _ he => (mem_filter.mp he).2,?_⟩
  intro B hB hn
  obtain ⟨v,hv,hd⟩ := outer_leaf (S := S) rfl (hB.trans hV) hn
  refine ⟨v,hv,?_⟩
  simp only [load,notMem_empty,ite_false,add_zero,nbr_internal (hB hv) hB]
  exact (card_le_card (nbr_mono le_rfl subset_union_right _)).trans hd

lemma cyc_split (ha : cyc S \ C = A) :
    within Aᶜ S = within C S ∪ within (cyc S)ᶜ S := by
  ext e
  simp only [within,mem_filter,mem_union]
  constructor
  · rintro ⟨he,hh⟩
    obtain ⟨x,y,hxy,h⟩ := card_eq_two.mp (ends_card e)
    have hx : x ∉ A := mem_compl.mp (hh (by rw [h];simp))
    have hy : y ∉ A := mem_compl.mp (hh (by rw [h];simp))
    have hf : (host S).Adj x y := ⟨hxy,e,he,h⟩
    by_cases hc : x ∈ cyc S
    · have hc' := cyc_closed hc hf
      have hx' : x ∈ C := by_contra fun hh' => hx (ha ▸ mem_sdiff.mpr ⟨hc,hh'⟩)
      have hy' : y ∈ C := by_contra fun hh' => hy (ha ▸ mem_sdiff.mpr ⟨hc',hh'⟩)
      exact Or.inl ⟨he,by rw [h];exact insert_subset hx' (singleton_subset_iff.mpr hy')⟩
    have hc' : y ∉ cyc S := fun hh' => hc (cyc_closed hh' hf.symm)
    refine Or.inr ⟨he,?_⟩
    rw [h]
    exact insert_subset (mem_compl.mpr hc) (singleton_subset_iff.mpr (mem_compl.mpr hc'))
  rintro (⟨he,hh⟩|⟨he,hh⟩)
  · exact ⟨he,fun x hx => mem_compl.mpr fun h => (mem_sdiff.mp (ha.symm ▸ h)).2 (hh hx)⟩
  exact ⟨he,fun x hx => mem_compl.mpr fun h => mem_compl.mp (hh hx) (mem_sdiff.mp (ha.symm ▸ h)).1⟩

def residual (C V : Finset (Fin n)) (m : ℕ) :=
  univ.filter fun T => T = within C T ∪ within V T ∧
    within C T ∈ legal C m ∧ within V T ∈ forests V ∅

lemma residual_mem (hc : verts S = C) (hm : size S = m) (ha : cyc S \ C = A) :
    within Aᶜ S ∈ residual C (C ∪ A)ᶜ m := by
  have hu : C ∪ A = cyc S := by
    rw [← ha,union_sdiff_of_subset (show C ⊆ cyc S from hc ▸ core_sub S)]
  have hv : C ⊆ Aᶜ := by
    rw [← ha]
    exact fun _ hx => mem_compl.mpr (fun hh => (mem_sdiff.mp hh).2 hx)
  have hf : (cyc S)ᶜ ⊆ Aᶜ := by
    rw [← ha]
    exact compl_subset_compl.mpr sdiff_subset
  rw [hu]
  apply mem_filter.mpr
  rw [within_nested hv,within_nested hf]
  have hV : (cyc S)ᶜ ⊆ (verts S)ᶜ := compl_subset_compl.mpr (core_sub S)
  exact ⟨mem_univ _,cyc_split ha,by rw [← hc,← hm]; exact within_legal S,within_free hV⟩

lemma residual_mass (hw : 0 ≤ w) (hd : Disjoint C V) (m : ℕ) :
    mass (residual C V m) w ≤ (legal C m).card * w^m * freeWeight w V.card 0 := by
  have he : mass (legal C m) w = (legal C m).card * w^m := by
    rw [mass,sum_eq_card_nsmul (b := w^m),nsmul_eq_mul]
    intro T hT
    rw [(mem_filter.mp hT).2.1]
  calc
    _ ≤ ∑ p ∈ legal C m ×ˢ forests V ∅, w^p.1.card*w^p.2.card := by
      refine sum_le_sum_of_injOn (fun S => (within C S,within V S)) ?_ ?_ ?_ ?_
      · intro S hS U hU hh
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
        exact (mem_filter.mp hS).2.1.trans (by rw [h₁,h₂,← (mem_filter.mp hU).2.1])
      · intro p hp
        obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
        exact mem_product.mpr (mem_filter.mp hS).2.2
      · intro S hS
        have hc := congrArg card (mem_filter.mp hS).2.1
        rw [card_union_of_disjoint (within_disjoint hd _)] at hc
        exact (congrArg (w^·) hc).le.trans (pow_add _ _ _).le
      intro p _ _
      positivity
    _ = mass (legal C m) w * mass (forests V ∅) w := by
      rw [sum_product]
      simp only [mass,← mul_sum,← sum_mul]
    _ ≤ _ := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (mass_free hw (empty_subset _)) (by positivity)

def part (C A : Finset (Fin n)) (m : ℕ) (S : EdgeSet n) :=
  verts S = C ∧ size S = m ∧ cyc S \ C = A

def exterior (s b t : ℕ) (w : ℝ) :=
  ((s:ℝ)+t)^t*w^t*freeWeight w (b-t) 0

def layer (n m : ℕ) (w x : ℝ) (s t : ℕ) :=
  normalizer n w * ((6 * exp (-m) * (tilt x 0)^s * renewal (2*m+1) s (2*m) (x*exp 0)) *
    exterior s (n-s) t w)

lemma layer_le (hw : 0 < w) {x : ℝ} (hx : 0 ≤ x)
    (hxx : x^2 = 2*m*w) (hd : Disjoint C A) :
    prob (independent (w/(1+w))) (part C A m) ≤ layer n m w x C.card A.card := by
  let W := univ.filter (part C A m)
  have h (S : EdgeSet n) (hS : S ∈ W) : Rooted C A S := by
    obtain ⟨hc,_,ha⟩ := (mem_filter.mp hS).2
    rw [← ha,← hc]
    exact cyc_rooted _
  have hy (S : EdgeSet n) (hS : S ∈ W) :
      within Aᶜ S ∈ residual C (C ∪ A)ᶜ m := by
    obtain ⟨hc,hm,ha⟩ := (mem_filter.mp hS).2
    exact residual_mem hc hm ha
  have hd' : Disjoint C (C ∪ A)ᶜ :=
    disjoint_left.mpr fun _ hc hv => mem_compl.mp hv (mem_union_left _ hc)
  have hres := residual_mass hw.le hd' m
  rw [card_compl,Fintype.card_fin,card_union_of_disjoint hd,← Nat.sub_sub] at hres
  have hint := interior_bound hw hx hxx 0 C
  rw [zero_mul,exp_zero,mul_one] at hint
  rw [prob,← sum_filter]
  simp_rw [independent_eq hw]
  rw [← mul_sum,layer]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine (rooted_mass hw.le hd h hy).trans ?_
  refine (mul_le_mul_of_nonneg_left (hres.trans
    (mul_le_mul_of_nonneg_right hint (free_nonneg hw.le _ _))) (by positivity)).trans_eq ?_
  unfold exterior
  rw [exp_zero]
  ring

end

end CliqueSubdivisions.Cyclic
