module

public import FiberBound.CartesianGraph

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory

namespace Cartesian

variable {V W G H : Type} [Group G] [Group H]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}
variable {U : W → W → Prop} {f : H ≃ W} {T : Finset H}

lemma sum_lub {A B C : Set ℝ} {a b : ℝ} (ha : IsLUB A a) (hb : IsLUB B b)
    (hu : a+b ∈ upperBounds C) (hl : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ C) :
    IsLUB C (a+b) := by
  refine ⟨hu,fun z hz => ?_⟩
  rw [← le_sub_iff_add_le]
  refine ha.2 fun x hx => le_sub_iff_add_le.mpr ?_
  rw [← le_sub_iff_add_le']
  exact hb.2 fun y hy => le_sub_iff_add_le'.mpr (hz (hl _ hx _ hy))

/-- Apply the finite-set bound on each nonempty slice, then sum over slices. -/
lemma slice_bound {Z : Type} (K : Finset Z) (p : Z → V) (q : Z → W)
    (hinj : ∀ x y, p x = p y → q x = q y → x = y)
    {a : ℝ} (ha : a ∈ upperBounds (finiteScores R)) :
    ∑ z ∈ K, induced R (sectionAt K p q (q z)) (p z) ≤ a * K.card := by
  have hm : ∀ z ∈ K, q z ∈ K.image q := fun _ hz => mem_image_of_mem q hz
  rw [mul_comm,← nsmul_eq_mul,← sum_const,← sum_fiberwise_of_maps_to hm,
    ← sum_fiberwise_of_maps_to hm (fun _ => a)]
  refine sum_le_sum fun w hw => ?_
  let F := K.filter fun z => q z = w
  have hi : Set.InjOn p (F : Set Z) := by
    intro x hx y hy h
    exact hinj x y h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hp : (sectionAt K p q w).Nonempty := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact ⟨p z,mem_image_of_mem p (mem_filter.mpr ⟨hz,rfl⟩)⟩
  have hu := ha (show _ ∈ finiteScores R from ⟨_,hp,rfl⟩)
  rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr hp)] at hu
  have heq : ∑ z ∈ F, induced R (sectionAt K p q (q z)) (p z) =
      ∑ v ∈ sectionAt K p q w, induced R (sectionAt K p q w) v := by
    change _ = ∑ v ∈ F.image p, induced R (sectionAt K p q w) v
    rw [sum_image hi]
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  rw [heq,sum_const,nsmul_eq_mul,mul_comm]
  rwa [show (sectionAt K p q w).card = F.card from card_image_of_injOn hi] at hu

lemma finite_upper (he : cayley R e S) (hf : cayley U f T) {a c : ℝ}
    (ha : a ∈ upperBounds (finiteScores R)) (hc : c ∈ upperBounds (finiteScores U)) :
    a+c ∈ upperBounds (finiteScores (adj R U)) := by
  rintro _ ⟨K,hK,rfl⟩
  have heq (z : V × W) (_ : z ∈ K) :
      induced (adj R U) K z = induced R (row K z.2) z.1 + induced U (col K z.1) z.2 :=
    degree he hf _ _ _
  rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr hK),sum_congr rfl heq,
    sum_add_distrib,add_mul]
  exact add_le_add
    (slice_bound K Prod.fst Prod.snd (fun _ _ h h' => Prod.ext h h') ha)
    (slice_bound K Prod.snd Prod.fst (fun _ _ h h' => Prod.ext h' h) hc)

/-- A rectangle realizes the sum of the mean degrees of its factors. -/
lemma finite_lower (he : cayley R e S) (hf : cayley U f T) {a c : ℝ}
    (ha : a ∈ finiteScores R) (hc : c ∈ finiteScores U) :
    a+c ∈ finiteScores (adj R U) := by
  obtain ⟨K,hK,rfl⟩ := ha
  obtain ⟨L,hL,rfl⟩ := hc
  have hp : (0:ℝ) < K.card := by exact_mod_cast card_pos.mpr hK
  have hq : (0:ℝ) < L.card := by exact_mod_cast card_pos.mpr hL
  refine ⟨_,hK.product hL,?_⟩
  have heq : ∑ z ∈ K ×ˢ L, induced (adj R U) (K ×ˢ L) z =
      L.card * (∑ v ∈ K, induced R K v) + K.card * ∑ w ∈ L, induced U L w := by
    rw [sum_product]
    have h (v : V) (hv : v ∈ K) : ∑ w ∈ L, induced (adj R U) (K ×ˢ L) (v,w) =
        ∑ w ∈ L, (induced R K v + induced U L w) :=
      sum_congr rfl fun _ hw => degree_rect he hf hv hw
    rw [sum_congr rfl h]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  rw [heq,card_product,Nat.cast_mul]
  field_simp

lemma finite_lub (he : cayley R e S) (hf : cayley U f T) {a c : ℝ}
    (ha : IsLUB (finiteScores R) a) (hc : IsLUB (finiteScores U) c) :
    IsLUB (finiteScores (adj R U)) (a+c) :=
  sum_lub ha hc (finite_upper he hf ha.1 hc.1)
    (fun _ hx _ hy => finite_lower he hf hx hy)

end Cartesian
end FiberBound
