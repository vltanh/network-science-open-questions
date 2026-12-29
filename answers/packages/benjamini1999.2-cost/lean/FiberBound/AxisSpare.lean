module

public import FiberBound.AxisGates

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Capacity

open Virtual (letter back)
open Virtual.Tree (route)

def west (r x : Words) : Prop := route (r*x⁻¹) = some (false,false)

/-- Choose an extreme position away from the first step toward the root. -/
def spare (A : Finset ℕ) (r x : Words) : Point :=
  if west r x then point x (A.sup id) else point x 0

variable {A : Finset ℕ} {K : Finset Point} {x y r : Words} {e : Gate} {i j : ℕ}

lemma sup_mem (h₀ : 0 ∈ A) : A.sup id ∈ A := by
  obtain ⟨u,hu,he⟩ := sup_mem_of_nonempty (f := id) (s := A) ⟨0,h₀⟩
  rw [←he]
  exact hu

lemma west_shift (h : route (r*x⁻¹) ≠ some (false,true)) (hi : 0 < i) :
    west r (horiz^i*x) := by
  have inv : horiz⁻¹ = letter (false,false) := Virtual.Tree.inv_letter (false,true)
  unfold west
  rw [mul_inv_rev,←mul_assoc,← inv_pow, inv]
  exact walk_pow _ _ i h hi

lemma west_out (h : west r x) (i : ℕ) : west r (horiz^i*x) := by
  by_cases he : i = 0
  · simpa [he]
  exact west_shift (by rw [show route (r*x⁻¹) = _ from h]; decide) (Nat.pos_of_ne_zero he)

lemma spare_inj (A : Finset ℕ) (r : Words) : Function.Injective (spare A r) := by
  intro x y h
  unfold spare at h
  by_cases hx : west r x <;> by_cases hy : west r y
  · rw [ite_eq_left hx,ite_eq_left hy] at h
    exact mul_left_cancel (congrArg Prod.fst h)
  · rw [ite_eq_left hx,ite_eq_right hy,point_zero] at h
    exact (hy ((show horiz^(A.sup id)*x = y from congrArg Prod.fst h) ▸
      west_out hx (A.sup id))).elim
  · rw [ite_eq_right hx,ite_eq_left hy,point_zero] at h
    exact (hx ((show horiz^(A.sup id)*y = x from congrArg Prod.fst h.symm) ▸
      west_out hy (A.sup id))).elim
  rw [ite_eq_right hx,ite_eq_right hy,point_zero,point_zero] at h
  exact congrArg Prod.fst h

lemma spare_off (hx : ¬ ∃ d, toward r (x,d)) (he : toward r e) (hi : i ∈ A) :
    spare A r x ≠ point e.1 i := by
  intro hv
  rw [spare] at hv
  by_cases hw : west r x
  · rw [ite_eq_left hw] at hv
    have hle : i ≤ A.sup id := le_sup (f := id) hi
    have hx' : horiz^(A.sup id-i) * x = e.1 := by
      apply mul_left_cancel (a := horiz^i)
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hle]
      exact congrArg Prod.fst hv
    have h₁ := west_out hw (A.sup id-i)
    rw [hx'] at h₁
    unfold west at h₁
    unfold toward at he
    simp [he] at h₁
  rw [ite_eq_right hw,point_zero] at hv
  have hx' : x = horiz^i * e.1 := congrArg Prod.fst hv
  by_cases h : i = 0
  · rw [h,pow_zero,one_mul] at hx'
    exact hx ⟨e.2,hx'.symm ▸ he⟩
  rw [hx'] at hw
  apply hw
  apply west_shift _ (Nat.pos_of_ne_zero h)
  unfold toward at he
  simp [he]

def loose (A : Finset ℕ) (K : Finset Point) (r : Words) :=
  (full A K).filter fun x => ¬ ∃ d, toward r (x,d)

def incoming (A : Finset ℕ) (K : Finset Point) (r : Words) :=
  (gates A K r).filter fun e => (slots A K e.1).card = A.card

def outgoing (A : Finset ℕ) (K : Finset Point) (r : Words) :=
  (gates A K r).filter fun e => (slots A K (turn e).1).card = A.card

lemma start_count (A : Finset ℕ) (K : Finset Point) (r : Words) :
    (loose A K r).card + (incoming A K r).card = (full A K).card := by
  rw [←card_filter_add_card_filter_not (s := full A K) (fun x => ∃ d, toward r (x,d)),
    add_comm]
  congr 1
  refine card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    obtain ⟨hg,heq⟩ := mem_filter.mp he
    obtain ⟨hn,ht⟩ := mem_gates.mp hg
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_starts.mpr hn,heq⟩,e.2,ht⟩
  · intro e he f hf h
    exact (toward_unique (mem_gates.mp (mem_filter.mp he).1).2
      (mem_gates.mp (mem_filter.mp hf).1).2 (congrArg (fun x => point x 0) h)).1
  intro x hx
  obtain ⟨hs,d,hd⟩ := mem_filter.mp hx
  obtain ⟨hh,heq⟩ := mem_filter.mp hs
  exact ⟨(x,d),mem_filter.mpr ⟨mem_gates.mpr ⟨mem_starts.mp hh,hd⟩,heq⟩,rfl⟩


def sites (A : Finset ℕ) (K : Finset Point) (r : Words) : Finset (Σ _ : Gate, ℕ) :=
  (gates A K r).sigma fun e => slots A K e.1

def visit (p : Σ _ : Gate, ℕ) := point p.1.1 p.2

lemma visit_unique : Set.InjOn visit (sites A K r : Set (Σ _ : Gate, ℕ)) := by
  intro u hu v hv h
  obtain ⟨h₁,h₂⟩ := toward_unique (mem_gates.mp (mem_sigma.mp hu).1).2
    (mem_gates.mp (mem_sigma.mp hv).1).2 (show point u.1.1 u.2 = point v.1.1 v.2 from h)
  exact Sigma.ext h₁ (heq_of_eq h₂)

lemma space (h₀ : 0 ∈ A) (K : Finset Point) (r : Words) :
    (∑ e ∈ gates A K r, (slots A K e.1).card) + (loose A K r).card ≤ K.card := by
  have hdis : Disjoint ((sites A K r).image visit) ((loose A K r).image (spare A r)) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨x,hx,he⟩ := mem_image.mp hw
    obtain ⟨hg,hi⟩ := mem_sigma.mp hp
    exact spare_off (mem_filter.mp hx).2 (mem_gates.mp hg).2 (mem_slots.mp hi).1 he
  have hin : (sites A K r).image visit ∪ (loose A K r).image (spare A r) ⊆ K := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      exact (mem_slots.mp (mem_sigma.mp hp).2).2
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    have h := (mem_full h₀).mp (mem_filter.mp hx).1
    unfold spare
    split
    · exact h _ (sup_mem h₀)
    · exact h _ h₀
  have h := card_le_card hin
  rw [card_union_of_disjoint hdis,card_image_of_injOn visit_unique,
    card_image_of_injective _ (spare_inj A r),sites,card_sigma] at h
  exact h

lemma endpoints (h₀ : 0 ∈ A) (K : Finset Point) (r : Words) :
    (incoming A K r).card + (outgoing A K r).card ≤ 2*(full A K).card := by
  have hd : Disjoint (incoming A K r) ((outgoing A K r).image turn) := by
    refine disjoint_left.mpr ?_
    intro e he h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact (toward_flip _ _).mp (mem_gates.mp (mem_filter.mp he).1).2
      (mem_gates.mp (mem_filter.mp hf).1).2
  have hin : incoming A K r ∪ (outgoing A K r).image turn ⊆ full A K ×ˢ univ := by
    intro e he
    refine mem_product.mpr ⟨(mem_full h₀).mpr (slots_equal.mp ?_),mem_univ _⟩
    rcases mem_union.mp he with he | he
    · exact (mem_filter.mp he).2
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hf).2
  have h := card_le_card hin
  rw [card_union_of_disjoint hd,card_image_of_injective _ turn_inj,card_product] at h
  simpa [mul_comm] using h

end Capacity

end Axis

end FiberBound
