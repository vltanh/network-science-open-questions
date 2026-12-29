module

public import FiberBound.General

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Clique

open MeasureTheory

variable {V G H : Type} [Group G] [Group H] [Fintype H]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

def adj (R : V → V → Prop) (u v : V × H) :=
  (R u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)

def chart (e : G ≃ V) (H : Type) := e.prodCongr (Equiv.refl H)

def generators (S : Finset G) (H : Type) [Group H] [Fintype H] :=
  (S ×ˢ ({1} : Finset H)) ∪ (({1} : Finset G) ×ˢ (univ.erase (1:H)))

lemma separate (S : Finset G) (H : Type) [Group H] [Fintype H] :
    Disjoint (S ×ˢ ({1} : Finset H)) (({1} : Finset G) ×ˢ (univ.erase (1:H))) := by
  rw [disjoint_left]
  intro p h h'
  exact (mem_erase.mp (mem_product.mp h').2).1 (mem_singleton.mp (mem_product.mp h).2)

lemma card_generators (S : Finset G) (H : Type) [Group H] [Fintype H] :
    (generators S H).card = S.card + (Fintype.card H-1) := by
  rw [generators,card_union_of_disjoint (separate _ _)]
  simp [card_erase_of_mem]

lemma model (he : cayley R e S) (H : Type) [Group H] [Fintype H] :
    cayley (adj R) (chart e H) (generators S H) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [generators,mem_union,mem_product,mem_product]
    exact fun h => h.elim (fun h => he.1 h.1) (fun h => (mem_erase.mp h.2).1 rfl)
  · rintro ⟨g,h⟩ ht
    simp only [generators,mem_union,mem_product,mem_erase,mem_singleton,mem_univ,
      and_true,Prod.fst_inv,Prod.snd_inv,inv_eq_one,ne_eq] at ht ⊢
    rcases ht with ⟨hg,rfl⟩|⟨rfl,hh⟩
    · exact Or.inl ⟨he.2.1 _ hg,rfl⟩
    · exact Or.inr ⟨rfl,hh⟩
  · let D := Subgroup.closure (generators S H : Set (G × H))
    have hl : Subgroup.closure (S : Set G) ≤ D.comap (MonoidHom.inl G H) := by
      refine (Subgroup.closure_le _).mpr fun g hg => Subgroup.subset_closure ?_
      exact mem_union_left _ (mem_product.mpr ⟨hg,mem_singleton_self _⟩)
    rw [he.2.2.1] at hl
    apply D.eq_top_iff'.mpr
    rintro ⟨g,h⟩
    have ha : (g,(1:H)) ∈ D := hl (Subgroup.mem_top g)
    have hb : ((1:G),h) ∈ D := by
      by_cases h1 : h = 1
      · subst h; exact D.one_mem
      exact Subgroup.subset_closure (mem_union_right _
        (mem_product.mpr ⟨mem_singleton_self _,mem_erase.mpr ⟨h1,mem_univ _⟩⟩))
    simpa using D.mul_mem ha hb
  · rintro ⟨g,h⟩ ⟨g',h'⟩
    simp [adj,chart,generators,he.2.2.2,inv_mul_eq_one,eq_comm]
    tauto

def layer (K : Finset (V × H)) (h : H) :=
  (K.filter fun p => p.2 = h).image Prod.fst

omit [Group H] [Fintype H] in
@[simp] lemma mem_layer {K : Finset (V × H)} {h : H} {v : V} :
    v ∈ layer K h ↔ (v,h) ∈ K := by
  simp [layer,Prod.exists]

omit [Group H] in
lemma layer_sum (K : Finset (V × H)) (f : V × H → ℝ) :
    ∑ p ∈ K, f p = ∑ h, ∑ v ∈ layer K h, f (v,h) := by
  rw [← sum_fiberwise K Prod.snd]
  refine sum_congr rfl fun h _ => sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ hp
    obtain ⟨h,rfl⟩ := mem_filter.mp hp
    exact mem_layer.mpr h
  · intro p hp q hq he
    exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · intro x hx
    exact ⟨(x,h),mem_filter.mpr ⟨mem_layer.mp hx,rfl⟩,rfl⟩
  · intro p hp
    rw [← (mem_filter.mp hp).2]

lemma degree (he : cayley R e S) (K : Finset (V × H)) (v : V) (h : H) :
    induced (adj R) K (v,h) = induced R (layer K h) v +
      ∑ t ∈ univ.erase (1:H), if (v,h*t) ∈ K then (1:ℝ) else 0 := by
  obtain ⟨g,rfl⟩ := e.surjective v
  change induced (adj R) K (chart e H (g,h)) = _
  rw [(model he H).degree,generators,sum_union (separate _ _),sum_product,sum_product,
    he.degree]
  simp only [sum_singleton,chart,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
    Prod.mk_mul_mk,mul_one,mem_layer]

lemma degree_le (he : cayley R e S) (K : Finset (V × H)) (v : V) (h : H)
    (k : ℕ) (hk : Fintype.card H = k+1) :
    induced (adj R) K (v,h) ≤ induced R (layer K h) v + k := by
  rw [degree he]
  refine add_le_add le_rfl ?_
  have ht := sum_le_card_nsmul (univ.erase (1:H))
    (fun t => if (v,h*t) ∈ K then (1:ℝ) else 0) 1 (by intro t _; split <;> norm_num)
  simpa [card_erase_of_mem,hk] using ht

lemma degree_full (he : cayley R e S) (K : Finset V) (v : V) (hv : v ∈ K) (h : H)
    (k : ℕ) (hk : Fintype.card H = k+1) :
    induced (adj R) (K ×ˢ univ) (v,h) = induced R K v + k := by
  have hp : layer (K ×ˢ univ) h = K := by ext; simp
  rw [degree he,hp]
  simp [hv,card_erase_of_mem,hk]

lemma lower_score (he : cayley R e S) (k : ℕ) (hk : Fintype.card H = k+1)
    {a : ℝ} (ha : a ∈ finiteScores R) :
    a + k ∈ finiteScores (adj (H := H) R) := by
  obtain ⟨K,hK,rfl⟩ := ha
  have h0 : (0:ℝ) < K.card := by exact_mod_cast card_pos.mpr hK
  have h1 : (0:ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  refine ⟨_,hK.product univ_nonempty,?_⟩
  rw [sum_product,card_product,card_univ,Nat.cast_mul]
  have heq (v : V) (hv : v ∈ K) :
      ∑ h : H, induced (adj R) (K ×ˢ univ) (v,h) =
        Fintype.card H * (induced R K v+k) := by simp [degree_full he K v hv _ k hk,mul_add]
  rw [sum_congr rfl heq,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  field_simp

lemma score_limit (he : cayley R e S) (k : ℕ) (hk : Fintype.card H = k+1)
    {a : ℝ} (ha : IsLUB (finiteScores R) a) :
    IsLUB (finiteScores (adj (H := H) R)) (a+k) := by
  constructor
  · rintro _ ⟨K,hK,rfl⟩
    rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr hK),layer_sum]
    have hc : (K.card:ℝ) = ∑ h, ((layer K h).card:ℝ) := by
      simpa using layer_sum K (fun _ => 1)
    rw [hc,mul_sum]
    refine sum_le_sum fun h _ => ?_
    rcases (layer K h).eq_empty_or_nonempty with h0|h1
    · simp [h0]
    have hp : (0:ℝ) < (layer K h).card := by exact_mod_cast card_pos.mpr h1
    have hq := ha.1 (show _ ∈ finiteScores R from ⟨_,h1,rfl⟩)
    rw [div_le_iff₀ hp] at hq
    refine (sum_le_sum fun v _ => degree_le he K v h k hk).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    linarith
  · intro y hy
    rw [← le_sub_iff_add_le]
    exact ha.2 (fun _ ht => le_sub_iff_add_le.mpr (hy (lower_score he k hk ht)))

end Clique

end FiberBound
