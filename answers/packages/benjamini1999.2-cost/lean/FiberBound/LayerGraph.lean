module

public import FiberBound.Coordinates
public import FiberBound.Transfer

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Layer

open Incidence
open scoped BigOperators

variable {Q : Type}

variable {I M : Type} [Group M] (L : I → Finset Q)

def edge (J : Finset Q) (v w : Point L M) : Prop :=
  ∃ i, L i ⊆ chosen J v.2 ∧ L i ⊆ chosen J w.2 ∧
    ∃ b : M, b ≠ 1 ∧ w.1 = stepAt L i b * v.1

lemma edge_symm {J : Finset Q} {v w : Point L M} (h : edge L J v w) : edge L J w v := by
  obtain ⟨i,hi,hj,b,hb,hw⟩ := h
  exact ⟨i,hj,hi,b⁻¹,inv_ne_one.mpr hb,by rw [hw,step_cancel]⟩

lemma edge_irrefl (J : Finset Q) (v : Point L M) : ¬edge L J v v := by
  rintro ⟨i,_,_,b,hb,h⟩
  exact step_ne L hb _ h.symm

lemma swap_card (A : Finset Q) (i j : Q) :
    A.card ≤ (A ∩ chosen A (Equiv.swap i j)).card + 1 := by
  have h : (A \ chosen A (Equiv.swap i j)).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    have aux (x : Q) (h : x ∈ A \ chosen A (Equiv.swap i j)) :
        (x = i ∧ j ∉ A) ∨ (x = j ∧ i ∉ A) := by
      simp [mem_chosen] at h
      by_cases hi : x = i
      · exact Or.inl ⟨hi,by simpa [hi] using h.2⟩
      by_cases hj : x = j
      · exact Or.inr ⟨hj,by simpa [hj] using h.2⟩
      exact (h.2 (by simpa [Equiv.swap_apply_of_ne_of_ne hi hj] using h.1)).elim
    have ha' := aux a ha
    have hb' := aux b hb
    have ha := (mem_sdiff.mp ha).1
    rcases ha' with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases hb' with ⟨rfl,h'⟩|⟨rfl,h'⟩ <;> tauto
  have he := card_sdiff_add_card_inter A (chosen A (Equiv.swap i j))
  omega

def allLabels (J : Finset Q) : Prop :=
  (∀ i, (L i).card ≤ J.card) ∧
    (∀ A : Finset Q, J.card ≤ A.card+1 → ∃ i, L i ⊆ A)

lemma connect [Fintype Q] [Fintype M] (J : Finset Q) (hL : allLabels L J)
    (hm : 1 < Fintype.card M) (P : Point L M → Prop) (ho : P (1,1))
    (hs : ∀ v w, edge L J v w → P v → P w) (v : Point L M) : P v := by
  obtain ⟨b,hb⟩ := Fintype.exists_ne_of_one_lt_card hm 1
  have within (x : Atlas L M) (σ τ : Equiv.Perm Q) (h : P (x,σ)) : P (x,τ) := by
    obtain ⟨α,rfl⟩ : ∃ α, τ = α*σ := ⟨τ*σ⁻¹,by simp⟩
    induction α using Equiv.Perm.swap_induction_on with
    | one => simpa
    | swap_mul a i j _ ih =>
      rw [mul_assoc]
      have h' := swap_card (chosen J (a*σ)) i j
      rw [card_chosen,← choose_product] at h'
      obtain ⟨k,hk⟩ := hL.2 _ h'
      have hu := hk.trans inter_subset_left
      have hv := hk.trans inter_subset_right
      exact hs (stepAt L k b*x,a*σ) _ (edge_symm L ⟨k,hv,hu,b,hb,rfl⟩)
        (hs _ _ ⟨k,hu,hu,b,hb,rfl⟩ ih)
  obtain ⟨x,σ⟩ := v
  suffices ∀ τ, P (x,τ) by exact this σ
  refine atlas_induction L x (P := fun y => ∀ τ, P (y,τ)) (fun τ => within _ _ τ ho) ?_
  intro i c y ih τ
  by_cases hc : c = 1
  · simpa [hc] using ih τ
  obtain ⟨ρ,hρ⟩ := eligible_nonempty (hL.1 i)
  have he := (mem_eligible _ _ _).mp hρ
  exact within _ ρ τ (hs _ _ ⟨i,he,he,c,hc,rfl⟩ (ih ρ))

variable [Fintype Q]

def support (K : Finset (Point L M)) := K.image Prod.fst

@[simp] lemma mem_support {K : Finset (Point L M)} {x : Atlas L M} :
    x ∈ support L K ↔ (Bag.slice K x).Nonempty := by
  simp [support,Finset.Nonempty,Prod.exists]

lemma sum_bags (K : Finset (Point L M)) (f : Point L M → ℝ) :
    ∑ v ∈ K, f v = ∑ x ∈ support L K, ∑ σ ∈ Bag.slice K x, f (x,σ) := by
  rw [← sum_fiberwise_of_maps_to (t := support L K) (g := Prod.fst)
    (fun v hv => mem_image_of_mem Prod.fst hv) f]
  refine sum_congr rfl fun x _ => sum_bij (fun v _ => v.2) ?_ ?_ ?_ ?_
  · rintro ⟨y,a⟩ hv
    obtain ⟨h,rfl⟩ := mem_filter.mp hv
    exact Bag.mem_slice.mpr h
  · intro v hv w hw h
    exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) h
  · intro a ha
    exact ⟨(x,a),mem_filter.mpr ⟨Bag.mem_slice.mp ha,rfl⟩,rfl⟩
  · intro v hv
    rw [← (mem_filter.mp hv).2]

def entries (J : Finset Q) (C : Finset (Equiv.Perm Q)) (i : I) : ℝ :=
  (C ∩ eligible J (L i)).card

def size (J : Finset Q) (i : I) : ℝ := (eligible J (L i)).card

lemma entries_nonneg (J : Finset Q) (C : Finset (Equiv.Perm Q)) (i : I) :
    0 ≤ entries L J C i := by unfold entries; positivity

lemma entries_le (J : Finset Q) (C : Finset (Equiv.Perm Q)) (i : I) :
    entries L J C i ≤ size L J i := by
  unfold entries size
  exact_mod_cast card_le_card inter_subset_right

variable [Fintype I] [Fintype M]

def labels (J : Finset Q) (σ : Equiv.Perm Q) := univ.filter fun i => L i ⊆ chosen J σ

omit [Fintype Q] in
@[simp] lemma mem_labels (J : Finset Q) (σ : Equiv.Perm Q) (i : I) :
    i ∈ labels L J σ ↔ L i ⊆ chosen J σ := by simp [labels]

def neighbors (J : Finset Q) (v : Point L M) : Finset (Point L M) :=
  ((labels L J v.2 ×ˢ nonid M).sigma (fun p => eligible J (L p.1))).image
    (fun p => (stepAt L p.1.1 p.1.2 * v.1,p.2))

@[simp] lemma mem_neighbors {J : Finset Q} {v w : Point L M} :
    w ∈ neighbors L J v ↔ edge L J v w := by
  constructor
  · intro h
    obtain ⟨⟨⟨i,b⟩,σ⟩,hp,rfl⟩ := mem_image.mp h
    simp at hp
    exact ⟨i,hp.1.1,hp.2,b,hp.1.2,rfl⟩
  · rintro ⟨i,hi,hj,b,hb,he⟩
    exact mem_image.mpr ⟨⟨(i,b),w.2⟩,by simp [hi,hb,hj],Prod.ext he.symm rfl⟩

lemma neighbors_count (J : Finset Q) (v : Point L M) (K : Finset (Point L M))
    (C : Atlas L M → Finset (Equiv.Perm Q))
    (hc : ∀ w : Point L M, w ∈ K ↔ edge L J v w ∧ w.2 ∈ C w.1) :
    (K.card:ℝ) = ∑ i ∈ labels L J v.2, ∑ b ∈ nonid M,
      entries L J (C (stepAt L i b * v.1)) i := by
  let A := labels L J v.2 ×ˢ nonid M
  let B := fun p : I × M => C (stepAt L p.1 p.2 * v.1) ∩ eligible J (L p.1)
  have he : (A.sigma B).card = K.card := by
    refine card_bij (fun p _ => (stepAt L p.1.1 p.1.2 * v.1,p.2)) ?_ ?_ ?_
    · rintro ⟨⟨i,b⟩,σ⟩ h
      simp [A,B] at h
      exact (hc _).mpr ⟨⟨i,h.1.1,h.2.2,b,h.1.2,rfl⟩,h.2.1⟩
    · rintro ⟨⟨i,b⟩,σ⟩ h ⟨⟨j,c⟩,τ⟩ _ he
      simp [A] at h
      obtain ⟨rfl,rfl⟩ := unique_step L (i := i) (j := j) h.1.2
        (mul_right_cancel (congrArg Prod.fst he))
      have hστ : σ = τ := congrArg Prod.snd he
      subst τ; rfl
    · rintro ⟨w,σ⟩ hw
      obtain ⟨⟨i,hi,hj,b,hb,he⟩,hσ⟩ := (hc _).mp hw
      change w = _ at he
      subst w
      exact ⟨⟨(i,b),σ⟩,by simp [A,B,hi,hb,hj, show σ ∈ C _ from hσ],rfl⟩
  rw [← he,card_sigma,Nat.cast_sum,sum_product]
  rfl

omit [Fintype M] in
lemma labels_sum (J : Finset Q) (C : Finset (Equiv.Perm Q)) (f : I → ℝ) :
    ∑ σ ∈ C, ∑ i ∈ labels L J σ, f i = ∑ i, entries L J C i * f i := by
  simp_rw [labels,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,entries]
  congr 3
  ext; simp

lemma degree_card (J : Finset Q) (v : Point L M) :
    ((neighbors L J v).card:ℝ) = ∑ i ∈ labels L J v.2, (Fintype.card M-1:ℝ)*size L J i := by
  rw [neighbors_count L J v _ (fun _ => univ) (by simp)]
  simp [entries,size,card_nonid]

lemma induced_formula (J : Finset Q) (K : Finset (Point L M)) (v : Point L M) :
    induced (edge L J) K v = ∑ i ∈ labels L J v.2, ∑ b ∈ nonid M,
      entries L J (Bag.slice K (stepAt L i b*v.1)) i := by
  exact neighbors_count L J v _ (Bag.slice K) (fun w => by simp [and_comm])

lemma degree_sum (J : Finset Q) (K : Finset (Point L M)) :
    (∑ v ∈ K, induced (edge L J) K v) = ∑ x ∈ support L K, ∑ i : I,
      ∑ b ∈ nonid M, entries L J (Bag.slice K x) i * entries L J (Bag.slice K (stepAt L i b*x)) i := by
  rw [sum_bags]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [induced_formula]
  rw [labels_sum]
  simp only [mul_sum]

end Layer

end FiberBound
