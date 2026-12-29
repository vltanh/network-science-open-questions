module

public import FiberBound.AxisEstimate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Selection

open Virtual.Label

def pick (A : Finset ℕ) (K : Finset Point) := chosen A K (Virtual.Label.pin K)

def occupied (A : Finset ℕ) (K : Finset Point) :=
  ((pick A K) ×ˢ A).image fun p => point p.1 p.2

def credit (A : Finset ℕ) (K : Finset Point) (v : Point) : ℝ :=
  if v ∈ occupied A K then 1 else 0

variable {A : Finset ℕ} {x y : Words} {K : Finset Point}

lemma member (h₀ : 0 ∈ A) : x ∈ pick A K ↔
    ∃ d, toward (Virtual.Label.pin K) (x,d) ∧ (∀ i ∈ A, point x i ∈ K) ∧
      (∀ i ∈ A, point (vert d*x) i ∈ K) := by
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨hg,h₁,h₂⟩ := mem_filter.mp he
    exact ⟨e.2,(mem_gates.mp hg).2,slots_equal.mp h₁,slots_equal.mp h₂⟩
  rintro ⟨d,ht,h₁,h₂⟩
  refine mem_image.mpr ⟨(x,d),mem_filter.mpr ⟨?_,slots_equal.mpr h₁,slots_equal.mpr h₂⟩,rfl⟩
  exact mem_gates.mpr ⟨⟨0,mem_slots.mpr ⟨h₀,h₁ _ h₀⟩⟩,ht⟩

lemma selected_in (h₀ : 0 ∈ A) (hx : x ∈ pick A K) : (x,()) ∈ K := by
  simpa using (fits_chosen A K (Virtual.Label.pin K)).1 _ hx _ h₀

lemma point_shift (x y : Words) (i : ℕ) :
    point (x*y) i = shift y (point x i) := by
  simp [point,shift_apply,mul_assoc]

lemma shifted_point (x y : Words) (i : ℕ) :
    point (x*y) i ∈ translate y K ↔ point x i ∈ K := by
  rw [point_shift,translate,mem_map_equiv,Equiv.symm_apply_apply]

lemma shifted_pick (h₀ : 0 ∈ A) (hk : K.Nonempty) (x y : Words) :
    x*y ∈ pick A (translate y K) ↔ x ∈ pick A K := by
  rw [member h₀,member h₀,Virtual.Label.pin_shift y hk]
  apply exists_congr
  intro d
  simp only [toward,mul_inv_rev,←mul_assoc, mul_inv_cancel_right,shifted_point]

lemma covered_slot {v : Point} :
    v ∈ occupied A K ↔ ∃ x ∈ pick A K, ∃ i ∈ A, point x i = v := by
  simp [occupied,Prod.exists,and_assoc]

lemma occupied_sub (A : Finset ℕ) (K : Finset Point) : occupied A K ⊆ K := by
  intro v h
  obtain ⟨x,hx,i,hi,rfl⟩ := covered_slot.mp h
  exact (fits_chosen A K (Virtual.Label.pin K)).1 x hx i hi

lemma shifted_credit (h₀ : 0 ∈ A) (y : Words) (K : Finset Point) (v : Point) :
    credit A (K.map (shift y).toEmbedding) (shift y v) = credit A K v := by
  have he : shift y v ∈ occupied A (translate y K) ↔ v ∈ occupied A K := by
    by_cases hk : K.Nonempty
    · rw [covered_slot,covered_slot]
      refine ⟨?_,?_⟩
      · rintro ⟨x,hx,i,hi,he⟩
        obtain ⟨z,rfl⟩ := (Equiv.mulRight y).surjective x
        exact ⟨z,(shifted_pick h₀ hk z y).mp hx,i,hi,
          (shift y).injective ((point_shift z y i).symm.trans he)⟩
      rintro ⟨x,hx,i,hi,rfl⟩
      exact ⟨x*y,(shifted_pick h₀ hk x y).mpr hx,i,hi,point_shift x y i⟩
    have e : K = ∅ := not_nonempty_iff_eq_empty.mp hk
    simp [e,translate,occupied,pick,chosen,double,gates,starts]
  unfold credit
  unfold translate at he
  simp only [he]

lemma total_credit (A : Finset ℕ) (K : Finset Point) :
    ∑ v ∈ K, credit A K v = (A.card:ℝ)*(pick A K).card := by
  have hf := fits_chosen A K (Virtual.Label.pin K)
  have hc : (occupied A K).card = (pick A K).card * A.card := by
    rw [occupied,card_image_of_injOn,card_product]
    intro p hp q hq h
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    obtain ⟨g₁,g₂⟩ := mem_product.mp hq
    have he := hf.2 p.1 h₁ q.1 g₁ p.2 h₂ q.2 g₂ (congrArg Prod.fst h)
    refine Prod.ext he (point_inj q.1 ?_)
    change point p.1 p.2 = point q.1 q.2 at h
    rwa [he] at h
  have hu : {v ∈ K | v ∈ occupied A K} = occupied A K := by
    ext v
    rw [mem_filter,and_iff_right_iff_imp]
    exact fun h => occupied_sub _ _ h
  rw [show (∑ v ∈ K, credit A K v) = (∑ v ∈ K, if v ∈ occupied A K then (1:ℝ) else 0) from rfl,
    ←sum_filter,hu,sum_const,nsmul_eq_mul,hc]
  simp [mul_comm]

end Selection

end Axis

end FiberBound
