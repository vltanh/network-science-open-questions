module

public import FiberBound.VWindow

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Patch

open Virtual.Tree Relation

variable {A H : Type} {B : Window A}

abbrev Field (B : Window A) (H : Type) := FreeGroup A → Mask B H

/-- A finitely supported configuration with consistent restrictions. -/
def legal (f : Field B H) : Prop :=
  {x | f x ≠ (fun _ => false)}.Finite ∧ ∀ x i, agree i (f x) (f (letter i*x))

def view (B : Window A) (K : Finset (Site A H)) : Field B H :=
  fun x u => decide (shift x (site u) ∈ K)

@[simp] lemma selected (K : Finset (Site A H)) (x : FreeGroup A) (u : Slot B H) :
    view B K x u ↔ shift x (site u) ∈ K := by
  exact decide_eq_true_iff

@[simp] lemma selected_root (K : Finset (Site A H)) (x : FreeGroup A) (h : H) :
    view B K x (center B h) ↔ (x,h) ∈ K := by
  simp [site,center]

lemma legal_view (B : Window A) (K : Finset (Site A H)) : legal (view B K) := by
  constructor
  · let U := (B.val ×ˢ K).image fun p => p.1⁻¹ * p.2.1
    refine U.finite_toSet.subset fun x hx => ?_
    obtain ⟨u,hu⟩ := Function.ne_iff.mp (show view B K x ≠ (fun _ => false) from hx)
    have h : shift x (site u) ∈ K := (selected _ _ _).mp (by simpa using hu)
    exact mem_image.mpr ⟨(u.1.val,shift x (site u)),mem_product.mpr ⟨u.1.property,h⟩,
      show u.1.val⁻¹ * (u.1.val*x) = x from inv_mul_cancel_left _ _⟩
  · intro x d u v h
    unfold overlap at h
    simp only [view,h,shift_mul]

lemma readback {R : Site A H → Site A H → Prop} (hb : covers R B) {f : Field B H}
    (hf : legal f) (x : FreeGroup A) (u : Slot B H) :
    f x u = f (u.1.val * x) (center B u.2) := by
  suffices ∀ g (hg : g ∈ B.val), ∀ y, f y (⟨g,hg⟩,u.2) = f (g*y) (center B u.2) by
    exact this _ _ _
  intro g hg
  have path := hb.2 g hg
  revert hg
  induction path with
  | refl => intro h y; rw [one_mul]; rfl
  | @tail g z path hx ih =>
    intro hz y
    obtain ⟨_,d,rfl⟩ := hx
    have h : g ∈ B.val := by
      cases path with
      | refl => exact B.property
      | tail _ h => exact h.1
    have he := hf.2 y d (⟨g*letter d,hz⟩,u.2) (⟨g,h⟩,u.2) rfl
    rw [he, ih, mul_assoc]

variable [Fintype H]

lemma realized {R : Site A H → Site A H → Prop} (hb : covers R B)
    {f : Field B H} (hf : legal f) : ∃ K, view B K = f := by
  let T := hf.1.toFinset ×ˢ (univ : Finset H)
  let K := T.filter (fun v => f v.1 (center B v.2))
  have hh (x : FreeGroup A) (h : H) : (x,h) ∈ K ↔ f x (center B h) := by
    refine ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨?_,hx⟩⟩
    refine mem_product.mpr ⟨hf.1.mem_toFinset.mpr ?_,mem_univ _⟩
    change f x ≠ (fun _ => false)
    intro e
    simp [e] at hx
  refine ⟨K,?_⟩
  funext x u
  rw [readback hb hf x u]
  exact Bool.eq_iff_iff.mpr ((selected K x u).trans (hh _ _))

lemma root_state (s : Mask B H) : ∃ f : Field B H, legal f ∧ f 1 = s := by
  let K := (univ.filter fun u => s u).image site
  refine ⟨view B K,legal_view _ _,?_⟩
  funext u
  rw [Bool.eq_iff_iff,selected,shift_id]
  simp [K,site_inj.eq_iff]


variable {G : Type} [Group G] {R : Site A H → Site A H → Prop}
  {e : G ≃ Site A H} {S : Finset G}

lemma neighbor_count (he : treeChart R e S) (hb : covers R B)
    (K : Finset (Site A H)) (x : FreeGroup A) (h : H) :
    (#(univ.filter fun u : Slot B H => R (1,h) (site u) ∧ view B K x u):ℝ) =
      induced R K (x,h) := by
  unfold induced
  congr 1
  refine card_bij (fun u _ => shift x (site u)) ?_
    (fun u _ v _ huv => site_inj ((shift x).injective huv)) ?_
  · intro u hu
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨(selected _ _ _).mp h₂,?_⟩
    simpa only [move_center] using (he.shift_iff x _ _).mpr h₁
  · intro v hv
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
    have h : R (1,h) (shift x⁻¹ v) := by
      apply (he.shift_iff x _ _).mp
      rw [move_center,shift_mul,inv_mul_cancel,shift_id]
      exact h₂
    let u : Slot B H := (⟨_,hb.1 _ _ h⟩,(shift x⁻¹ v).2)
    have hu : shift x (site u) = v := by
      change shift x (shift x⁻¹ v) = v
      rw [shift_mul,inv_mul_cancel,shift_id]
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,h,(selected _ _ _).mpr (by rw [hu]; exact h₁)⟩,hu⟩

lemma score_fiber (he : treeChart R e S) (hb : covers R B) (t : ℝ)
    (K : Finset (Site A H)) (x : FreeGroup A) :
    score R t (view B K x) =
      ∑ v ∈ K with v.1 = x, (induced R K v - t) := by
  let U := univ.filter fun h : H => view B K x (center B h)
  have hh : (∑ h ∈ U, (induced R K (x,h) - t)) =
      ∑ v ∈ K with v.1 = x, (induced R K v - t) := by
    refine sum_bij (fun h _ => (x,h)) ?_ (fun _ _ _ _ e => (Prod.mk.inj e).2) ?_
      (fun _ _ => rfl)
    · exact fun h hh => mem_filter.mpr ⟨(selected_root K x h).mp (mem_filter.mp hh).2,rfl⟩
    · rintro ⟨y,h⟩ hv
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
      change y = x at h₂
      subst y
      exact ⟨h,mem_filter.mpr ⟨mem_univ _,(selected_root K _ _).mpr h₁⟩,rfl⟩
  rw [← hh,sum_sub_distrib,sum_const,nsmul_eq_mul,score,edges,
    ← sum_filter,Nat.cast_sum,mul_comm t]
  exact congrArg (fun z => z - U.card * t)
    (sum_congr rfl (fun h _ => neighbor_count he hb K x h))

lemma total_score (he : treeChart R e S) (hb : covers R B) (t : ℝ)
    (K : Finset (Site A H)) :
    (∑ᶠ x, score R t (view B K x)) = (∑ v ∈ K, induced R K v) - K.card*t := by
  have h : Function.support (fun x => score R t (view B K x)) ⊆
      (↑(K.image Prod.fst) : Set (FreeGroup A)) := by
    intro x hx
    by_contra hn
    have hh : (K.filter fun v => v.1 = x) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
      exact hn (mem_image.mpr ⟨v,mem_filter.mp hv⟩)
    apply hx
    dsimp only
    rw [score_fiber he hb,hh,sum_empty]
  rw [finsum_eq_sum_of_support_subset _ h]
  simp only [score_fiber he hb]
  rw [sum_fiberwise_of_maps_to (g := Prod.fst)
    (t := K.image Prod.fst) (s := K) (fun x hx => mem_image_of_mem _ hx)
    (fun v => induced R K v - t),sum_sub_distrib,sum_const,nsmul_eq_mul]


lemma scores_iff (he : treeChart R e S) (hb : covers R B) (t : ℝ) :
    (∀ x ∈ finiteScores R, x ≤ t) ↔
      ∀ f : Field B H, legal f → (∑ᶠ x, score R t (f x)) ≤ 0 := by
  constructor
  · intro h f hf
    obtain ⟨K,rfl⟩ := realized hb hf
    rw [total_score he hb,sub_nonpos,mul_comm]
    rcases K.eq_empty_or_nonempty with rfl | hK
    · simp
    · have hk : (0:ℝ) < K.card := by exact_mod_cast card_pos.mpr hK
      exact (div_le_iff₀ hk).mp (h _ ⟨K,hK,rfl⟩)
  · rintro h _ ⟨K,hK,rfl⟩
    have hh := h _ (legal_view _ K)
    rw [total_score he hb,sub_nonpos,mul_comm] at hh
    exact (div_le_iff₀ (by exact_mod_cast card_pos.mpr hK : (0:ℝ) < K.card)).mpr hh

end Patch

end Virtual

end FiberBound
