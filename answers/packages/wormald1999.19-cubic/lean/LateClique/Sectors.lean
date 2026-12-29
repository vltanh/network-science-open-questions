module

public import LateClique.Transition
public import LateClique.TailRecurrence

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {m k d j : ℕ} {E U : EdgeSet k} {R : Finset (Fin m)}
  {G : Graph (Fin k ⊕ Fin m)} {x y : Fin k} {v w : Fin m}


lemma sum_grid {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (S : Finset (A × B)) (f : A → B → ℝ) :
    (∑ p ∈ S, f p.1 p.2) = ∑ x, ∑ y, if (x,y) ∈ S then f x y else 0 := by
  rw [← Fintype.sum_prod_type (fun p : A × B => if p ∈ S then f p.1 p.2 else 0)]
  rw [sum_ite_mem,univ_inter]

lemma sum_symmetric (f : Fin k → Fin k → ℝ) (hs : ∀ x y, f x y = f y x)
    (hd : ∀ x, f x x = 0) :
    (∑ x, ∑ y, f x y) = 2 * ∑ x, ∑ y, if x < y then f x y else 0 := by
  rw [two_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rcases lt_trichotomy x y with h|h|h
  · simp [h,not_lt_of_ge h.le]
  · simp [h,hd]
  simp [h,not_lt_of_ge h.le,hs y x]

lemma sectors (hg : LastState d E U R G) (he : Target d E) (hu : U ⊆ E)
    (f : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → ℝ) (hf : ∀ x y, f x y = f y x) :
    ∑ p ∈ options d univ G, f p.1 p.2 =
      2 * (∑ p ∈ insidePairs E U, f (inl p.1) (inl p.2)) +
      2 * (∑ p ∈ support U ×ˢ R, f (inl p.1) (inr p.2)) +
      ∑ p ∈ outerOptions R, f (inr p.1) (inr p.2) := by
  let a (x y : Fin k ⊕ Fin m) := if (x,y) ∈ options d univ G then f x y else 0
  have hs (x y) : a x y = a y x := by
    have h : (x,y) ∈ options d univ G ↔ (y,x) ∈ options d univ G :=
      ⟨flip_option hg.valid.simple,flip_option hg.valid.simple⟩
    simp only [a,h,hf x y]
  have hl : (∑ x, ∑ y, a (inl x) (inl y)) =
      2 * ∑ p ∈ insidePairs E U, f (inl p.1) (inl p.2) := by
    have hd (x) : a (inl x) (inl x) = 0 := by simp [a]
    rw [sum_symmetric (fun x y => a (inl x) (inl y)) (fun _ _ => hs _ _) hd,
      sum_grid (insidePairs E U) (fun x y => f (inl x) (inl y))]
    congr 1
    refine sum_congr rfl (fun x _ => sum_congr rfl fun y _ => ?_)
    by_cases h : x < y
    · simp only [ite_eq_left h,a,hg.inner_option he hu h]
    have hn : (x,y) ∉ insidePairs E U := fun hp => h (mem_filter.mp hp).2.1
    simp [h,hn]
  have hm : (∑ x, ∑ y, a (inl x) (inr y)) =
      ∑ p ∈ support U ×ˢ R, f (inl p.1) (inr p.2) := by
    rw [sum_grid (support U ×ˢ R) (fun x y => f (inl x) (inr y))]
    simp only [a,hg.mixed_option he hu,mem_product]
  have hm' : (∑ y, ∑ x, a (inr y) (inl x)) =
      ∑ p ∈ support U ×ˢ R, f (inl p.1) (inr p.2) := by
    rw [sum_comm]
    simp_rw [show ∀ y x, a (inr y) (inl x) = a (inl x) (inr y) from fun _ _ => hs _ _]
    exact hm
  have hr : (∑ x, ∑ y, a (inr x) (inr y)) =
      ∑ p ∈ outerOptions R, f (inr p.1) (inr p.2) := by
    rw [sum_grid (outerOptions R) (fun x y => f (inr x) (inr y))]
    simp only [a,hg.outer_option]
  rw [sum_grid (options d univ G) f]
  change (∑ x, ∑ y, a x y) = _
  simp only [Fintype.sum_sum_type,sum_add_distrib,hl,hm,hm',hr]
  ring

lemma outer_card (R : Finset (Fin m)) : #(outerOptions R) = #R * (#R-1) := by
  have h : #(outerOptions R) = ∑ p ∈ outerOptions R, (1:ℕ) := by simp
  rw [h,outerOptions,sum_filter,sum_product]
  have hs (v : Fin m) (hv : v ∈ R) :
      (∑ w ∈ R, if v ≠ w then (1:ℕ) else 0) = #R-1 := by
    rw [← card_filter,filter_ne,card_erase_of_mem hv]
  rw [sum_congr rfl hs]
  simp

lemma outer_count (hr : #R = 2*j) : (#(outerOptions R):ℝ) = 2 * outsidePairs j := by
  rw [outer_card,hr]
  by_cases hj : j = 0
  · simp [hj,outsidePairs]
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2*j)]
  unfold outsidePairs
  push_cast
  ring

lemma option_count (hg : LastState d E U R G) (he : Target d E) (hu : U ⊆ E)
    (hr : #R = 2*j) : (#(options d univ G):ℝ) = 2 * pairCount E U j := by
  have h := sectors hg he hu (fun _ _ => 1) (fun _ _ => rfl)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_product,outer_count hr,hr] at h
  rw [h,pairCount]
  push_cast
  ring

end LateClique
