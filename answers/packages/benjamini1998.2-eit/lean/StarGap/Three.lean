module

public import StarGap.PathLaw
public import StarGap.SixSwitch

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

theorem region_candidates {G : Type} [AddCommGroup G] (N Λ : Finset G)
    (hN : 6 ≤ #N) (hsym : ∀ d ∈ N, -d ∈ N) :
    severalSquares (region N Λ) (· ∈ N) (· ∈ (exits N Λ).image Prod.fst) := by
  intro x w hw z hz _
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
  obtain ⟨b,_,rfl⟩ := mem_image.mp hz
  let T := N \ {a,b,-a}
  have hT : 3 ≤ #T := by
    have hpair := card_insert_le b ({-a} : Finset G)
    rw [card_singleton] at hpair
    have htriple := card_insert_le a ({b,-a} : Finset G)
    have hdiff := card_le_card_sdiff_add_card (s := N) (t := {a,b,-a})
    unfold T
    omega
  let f := fun c => x.val + c
  have hi : Function.Injective f := add_right_injective _
  apply le_trans (b := #(T.image f)) (by rw [card_image_of_injective T hi]; exact hT)
  apply card_le_card
  intro y hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
  exact eligible_iff.mpr (square_candidate N Λ hsym x a b c ha (mem_sdiff.mp hc).1
    (mem_sdiff.mp hc).2)

/-- Explicit signed bound in dimension three, including source and exit bonds. See `prop:three`. -/
theorem threeSigned (p : ℝ) (hp : 1/5 ≤ p) (hp' : p ≤ 1/2)
    (Λ : Finset (Fin 3 → ℤ)) (_hΛ : 0 ∉ Λ)
    {I C : Type} [Fintype I] (P : I → Λ → Finset (Fin 3 → ℤ))
    (extra : I → Finset C) (a : I → ℝ)
    (hP : ∀ i, regionTrace (latticeSteps 3) Λ (P i)) (ha : ∑ i, a i = 1) :
    (p-stepGap)^2 ≤ regionProb (latticeSteps 3) Λ (p-stepGap) *
      energy a (p+stepGap) (contacts P extra) := by
  have hr : 0 < p-stepGap := by unfold stepGap; linarith
  have hr' : p-stepGap ≤ 1 := by unfold stepGap; linarith
  have hdeg (x : Λ) : #(region (latticeSteps 3) Λ x) = 6 := by
    rw [degree_region,lattice_card]
  have he := region_candidates (latticeSteps 3) Λ (by rw [lattice_card]) (lattice_symm 3)
  exact endpoint_estimate _ _ _ _ hr hr'
    (sixSwitch p hp hp' _ _ _ hdeg he P extra a hP ha)

/-- Explicit gap given the counting lower bound and the planar upper bound. See `prop:three`. -/
theorem threeGap (hp : 1/5 ≤ pBond (latticeSteps 3)) (hp' : pBond (latticeSteps 3) ≤ 1/2) :
    pBond (latticeSteps 3) + 1/1000000 ≤ pEIT (latticeSteps 3) := by
  let N := latticeSteps 3
  let p := pBond N
  have hr : 0 < p-stepGap := by
    unfold stepGap p N
    linarith
  have hrp : p-stepGap < p := sub_lt_self _ (by unfold stepGap; norm_num)
  have ht : p+stepGap < 1 := by unfold stepGap p N; linarith
  have hp1 : p < 1 := by unfold p N; linarith
  have hs := subcritical_region N _ hr hrp hp1
  exact path_compare N (lattice_symm 3) (fun x => (∑ i, x i) % 2 = 0)
    (by simp) (lattice_flip 3) _ ht
      (region_tail N hr (hrp.trans hp1).le hs (threeSigned p hp hp'))

end StarGap
