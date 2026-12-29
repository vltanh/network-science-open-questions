module

public import SparseColours.BudgetStability

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {A B V I : Type} [Fintype A] [Fintype B] [Fintype V] [Fintype I]

def left (e : A ⊕ B ≃ V) : A ↪ V := Function.Embedding.inl.trans e.toEmbedding
def right (e : A ⊕ B ≃ V) : B ↪ V := Function.Embedding.inr.trans e.toEmbedding

def edgeMap (f : A ↪ V) (e : Pair A) : Pair V :=
  ⟨(f e.val.1,f e.val.2),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,f.injective.ne (ends e)⟩⟩

lemma sizes (e : A ⊕ B ≃ V) : Fintype.card V = Fintype.card A + Fintype.card B :=
  (Fintype.card_congr e).symm.trans Fintype.card_sum

lemma split_sum (e : A ⊕ B ≃ V) (f : V → ℝ) :
    ∑ v, f v = (∑ a, f (left e a)) + ∑ b, f (right e b) := by
  rw [← e.sum_comp f,Fintype.sum_sum_type]
  rfl

def classSize (f : V → I) (w : I) := ∑ v, if f v = w then (1:ℝ) else 0

def separated (f : V → I) (e : Pair V) := if f e.val.1 = f e.val.2 then (0:ℝ) else 1

omit [Fintype I] in
lemma split_size (e : A ⊕ B ≃ V) (f : V → I) (w : I) :
    classSize f w = classSize (f ∘ left e) w + classSize (f ∘ right e) w :=
  split_sum e (fun v => if f v = w then 1 else 0)

lemma diff_formula (f : V → I) :
    (Fintype.card V : ℝ) * (Fintype.card V - 1:ℝ) * avg (separated f) =
      (Fintype.card V : ℝ)^2 - ∑ w, classSize f w ^2 := by
  have hh : (∑ w, classSize f w ^2) =
      ∑ x, ∑ y, if f x = f y then (1:ℝ) else 0 := by
    unfold classSize
    simp only [sq,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp [eq_comm]
  have h : (∑ e, separated f e) =
      ∑ x, ∑ y, if f x = f y then (0:ℝ) else 1 := by
    have he := pair_total_diag (fun x y => if f x = f y then (0:ℝ) else 1)
    simpa [separated] using he.symm
  have hc : (∑ e, separated f e) + (∑ w, classSize f w ^2) = (Fintype.card V : ℝ)^2 := by
    rw [h,hh,← sum_add_distrib]
    have h₁ (x y : V) : (if f x = f y then (0:ℝ) else 1) +
        (if f x = f y then 1 else 0) = 1 := by split <;> simp
    simp only [← sum_add_distrib,h₁]
    simp [sq]
  by_cases h₀ : Fintype.card (Pair V) = 0
  · let _ := Fintype.card_eq_zero_iff.mp h₀
    simp only [sum_of_isEmpty,zero_add] at hc
    rw [← pair_normalise,h₀,Nat.cast_zero,zero_mul,hc,sub_self]
  rw [← pair_normalise,avg,mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr h₀)]
  exact eq_sub_of_add_eq hc



lemma split_quadratic (e : A ⊕ B ≃ V) (f : V → I) :
    let a : ℝ := Fintype.card A
    let b : ℝ := Fintype.card B
    a*b*(∑ w, classSize f w^2) ≤
      b*(a+b)*(∑ w, classSize (f ∘ left e) w^2) +
      a*(a+b)*(∑ w, classSize (f ∘ right e) w^2) := by
  intro a b
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [split_size e]
  nlinarith only [sq_nonneg (b*classSize (f ∘ left e) w - a*classSize (f ∘ right e) w)]

lemma split_separated (e : A ⊕ B ≃ V) (f : V → I)
    (ha : 0 < Fintype.card A) (hb : 0 < Fintype.card B) :
    (Fintype.card A - 1:ℝ) * avg (separated (f ∘ left e)) +
      (Fintype.card B - 1:ℝ) * avg (separated (f ∘ right e)) ≤
    (Fintype.card V - 1:ℝ) * avg (separated f) := by
  have h := split_quadratic e f
  dsimp at h
  have hn := diff_formula f
  rw [sizes e,Nat.cast_add] at hn ⊢
  let a : ℝ := Fintype.card A
  let b : ℝ := Fintype.card B
  apply le_of_mul_le_mul_left _ (show 0 < a*b*(a+b) by unfold a b; positivity)
  linear_combination h - a*b*hn + b*(a+b)*diff_formula (f ∘ left e) +
    a*(a+b)*diff_formula (f ∘ right e)


variable (q : ℕ) [NeZero q]

lemma success_profile (r : ℕ) (x : Graph V) :
    ∃ (I : Type) (_ : Fintype I) (f : V → I), ∀ d : Pair V,
      feasible q r (d ::ₘ x) = separated f d := by
  rcases lt_trichotomy (opt q x) r with h|rfl|h
  · refine ⟨V,inferInstance,id,fun d => ?_⟩
    have hs := opt_succ q x d
    simp [feasible,show opt q (d ::ₘ x) ≤ r by omega,separated,ends d]
  · let f := fun v (c : V → Fin q) => if cost q x c = opt q x then c v else 0
    refine ⟨(V → Fin q) → Fin q,inferInstance,f,fun d => ?_⟩
    have he : f d.val.1 = f d.val.2 ↔ fatal q x d := by
      rw [fatal_iff]
      constructor
      · intro hh c hc
        simpa [f,hc] using congrFun hh c
      · intro hh
        ext1 c
        dsimp only [f]
        split
        · exact hh c (by assumption)
        · rfl
    simp only [separated,he,fatal,feasible]
    split_ifs <;> first | rfl | omega
  · refine ⟨Unit,inferInstance,fun _ => (),fun d => ?_⟩
    have hg := opt_mono q (Multiset.le_cons_self x d)
    simp [feasible,show ¬ opt q (d ::ₘ x) ≤ r by omega,separated]

structure SplitLaw (A B V : Type) [Fintype A] [Fintype B] [Fintype V]
    (T u v : ℝ) where
  e : A ⊕ B ≃ V
  ha : 0 < Fintype.card A
  hb : 0 < Fintype.card B
  hT : 0 ≤ T
  hu : 0 ≤ u
  hv : 0 ≤ v
  hu' : Fintype.card V * T * u ≤ (Fintype.card A:ℝ) - 1
  hv' : Fintype.card V * T * v ≤ (Fintype.card B:ℝ) - 1

variable {T u v : ℝ} (p : SplitLaw A B V T u v)

include p in
lemma interpolate_step (r : ℕ) (x : Graph V) :
    T * (u * avg (fun d => feasible q r (edgeMap (left p.e) d ::ₘ x)) +
         v * avg (fun d => feasible q r (edgeMap (right p.e) d ::ₘ x))) ≤
    avg (fun d => feasible q r (d ::ₘ x)) := by
  obtain ⟨I',_,f,hf⟩ := success_profile q r x
  simp only [hf]
  change T * (u * avg (separated (f ∘ left p.e)) + v * avg (separated (f ∘ right p.e))) ≤
    avg (separated f)
  have hn : 0 < (Fintype.card V:ℝ) := by rw [sizes p.e]; exact_mod_cast Nat.add_pos_left p.ha _
  have nn {D : Type} [Fintype D] (g : D → I') : 0 ≤ avg (separated g) := by
    refine avg_nonneg fun j => ?_
    unfold separated
    split <;> norm_num
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc,mul_add,← mul_assoc,← mul_assoc]
  exact (add_le_add (mul_le_mul_of_nonneg_right p.hu' (nn _))
    (mul_le_mul_of_nonneg_right p.hv' (nn _))).trans
      ((split_separated p.e f p.ha p.hb).trans
        (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (nn _)))

end SparseColours.Occ
