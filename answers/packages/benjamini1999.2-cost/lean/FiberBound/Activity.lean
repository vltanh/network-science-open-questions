module

public import FiberBound.Stars
public import FiberBound.Selection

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

variable [Fintype Q] [Fintype I]

def permit (A B : Finset Q) := (A ∩ B).Nonempty ∨ B = ∅

def test (J : Finset Q) (C : Finset (Equiv.Perm Q)) (j : I) : ℝ :=
  ∑ i, oneIf (permit (L j) (L i)) * (entries L J C i)^2

def residual (J : Finset Q) (C : Finset (Equiv.Perm Q)) : ℝ :=
  ∑ i, entries L J C i * size L J i

variable [Nonempty I]

def witness (J : Finset Q) (C : Finset (Equiv.Perm Q)) :=
  (exists_max_image univ (test L J C) univ_nonempty).choose

def mainTerm (J : Finset Q) (C : Finset (Equiv.Perm Q)) :=
  test L J C (witness L J C)

def price (J : Finset Q) (m : ℕ) (C : Finset (Equiv.Perm Q)) : ℝ :=
  ((m:ℝ)-1) * mainTerm L J C + 2*Fintype.card (I × I)*residual L J C

lemma active_sum (J : Finset Q) (C : Finset (Equiv.Perm Q)) (x : Atlas L M) :
    ∑ i, oneIf (i ∈ active L x) * entries L J C i ^ 2 ≤ mainTerm L J C := by
  have he : ∃ j, ∀ i ∈ active L x, permit (L j) (L i) := by
    by_cases ha : (active L x).Nonempty
    · obtain ⟨j,hj⟩ := ha
      refine ⟨j,fun i hi => ?_⟩
      by_cases h : j = i
      · subst j
        rw [permit,inter_self]
        exact (L i).eq_empty_or_nonempty.symm
      obtain ⟨z,hz,hw⟩ := not_disjoint_iff.mp (active_pair L x hj hi h)
      exact Or.inl ⟨z,mem_inter.mpr ⟨hz,hw⟩⟩
    · exact ⟨Classical.arbitrary I,fun i hi => (ha ⟨i,hi⟩).elim⟩
  obtain ⟨j,hj⟩ := he
  refine le_trans ?_ ((exists_max_image univ (test L J C) univ_nonempty).choose_spec.2
    j (mem_univ _))
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hi : i ∈ active L x
  · rw [yes hi,yes (hj i hi)]
  · rw [no hi]; exact oneIf_nonneg _

def charge (J : Finset Q) (K : Finset (Point L M)) (x : Atlas L M) (i : I) (b : M) : ℝ :=
  oneIf (i ∈ active L x) * entries L J (Bag.slice K x) i ^ 2 / 2 +
    (if i ∉ active L (stepAt L i b * x) then entries L J (Bag.slice K x) i * size L J i else 0)

omit [Nonempty I] in
lemma charge_nonneg (J : Finset Q) (K : Finset (Point L M)) (x : Atlas L M) (i : I) (b : M) :
    0 ≤ charge L J K x i b := by
  unfold charge
  refine add_nonneg (div_nonneg (mul_nonneg (oneIf_nonneg _) (sq_nonneg _)) (by norm_num)) ?_
  split
  · exact mul_nonneg (entries_nonneg _ _ _ _) (by unfold size; positivity)
  · exact le_rfl

lemma charge_numbers (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hat : a ≤ t) (hbt : b ≤ t) (p q : Prop) [Decidable p] [Decidable q] :
    a*b ≤ (oneIf p * a^2/2 + (if ¬q then a*t else 0)) +
      (oneIf q * b^2/2 + (if ¬p then b*t else 0)) := by
  unfold oneIf
  split_ifs <;> nlinarith [sq_nonneg (a-b),mul_le_mul_of_nonneg_left hbt ha,
    mul_le_mul_of_nonneg_left hat hb]

omit [Nonempty I] in
lemma charge_edge (J : Finset Q) (K : Finset (Point L M)) (x : Atlas L M) (i : I) (b : M) :
    entries L J (Bag.slice K x) i * entries L J (Bag.slice K (stepAt L i b*x)) i ≤
      charge L J K x i b + charge L J K (stepAt L i b*x) i b⁻¹ := by
  rw [charge,charge,step_cancel]
  exact charge_numbers _ _ _ (entries_nonneg _ _ _ _) (entries_nonneg _ _ _ _)
    (entries_le _ _ _ _) (entries_le _ _ _ _) _ _

variable [Fintype M]

lemma charge_sum (J : Finset Q) (K : Finset (Point L M)) (x : Atlas L M) :
    2 * (∑ i, ∑ b ∈ nonid M, charge L J K x i b) ≤
      price L J (Fintype.card M) (Bag.slice K x) := by
  have hm : 1 ≤ (Fintype.card M:ℝ) := by exact_mod_cast (Fintype.card_pos (α := M))
  have h (i : I) (_ : i ∈ univ) :
      2 * (∑ b ∈ nonid M, charge L J K x i b) ≤
      (Fintype.card M-1:ℝ) * (oneIf (i ∈ active L x) * entries L J (Bag.slice K x) i^2) +
      2*Fintype.card (I × I) * (entries L J (Bag.slice K x) i * size L J i) := by
    unfold charge
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_nonid,← sum_filter,sum_const,nsmul_eq_mul]
    have hc : (((nonid M).filter fun b => i ∉ active L (stepAt L i b*x)).card:ℝ) ≤
        Fintype.card (I × I) := by exact_mod_cast inactive_bound L x i
    have ha := entries_nonneg L J (Bag.slice K x) i
    nlinarith [mul_le_mul_of_nonneg_right hc (mul_nonneg ha (ha.trans (entries_le _ _ _ _)))]
  rw [mul_sum]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,price]
  exact add_le_add (mul_le_mul_of_nonneg_left (active_sum _ _ _ _) (by linarith)) le_rfl

def arcs (A : Finset (Atlas L M)) :=
  (A ×ˢ ((univ : Finset I) ×ˢ nonid M)).filter
    fun p => stepAt L p.2.1 p.2.2 * p.1 ∈ A

def reverse (p : Atlas L M × I × M) : Atlas L M × I × M :=
  (stepAt L p.2.1 p.2.2 * p.1,p.2.1,p.2.2⁻¹)

omit [Nonempty I] [Fintype Q] in
lemma reverse_sum (A : Finset (Atlas L M)) (f : Atlas L M × I × M → ℝ) :
    (∑ p ∈ arcs L A, f (reverse L p)) = ∑ p ∈ arcs L A, f p := by
  have hm (p : Atlas L M × I × M) (h : p ∈ arcs L A) : reverse L p ∈ arcs L A := by
    obtain ⟨x,i,b⟩ := p
    simp [arcs] at h
    simp [arcs,reverse,h]
  exact sum_bij' (fun p _ => reverse L p) (fun p _ => reverse L p) hm hm
    (fun p _ => by simp [reverse]) (fun p _ => by simp [reverse]) (fun _ _ => rfl)

omit [Nonempty I] in
lemma sum_arcs (J : Finset Q) (K : Finset (Point L M)) :
    (∑ v ∈ K, induced (edge L J) K v) =
      ∑ p ∈ arcs L (support L K), entries L J (Bag.slice K p.1) p.2.1 *
        entries L J (Bag.slice K (reverse L p).1) p.2.1 := by
  rw [degree_sum,arcs,sum_filter,sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  by_cases h : stepAt L i b*x ∈ support L K
  · simp only [reverse,h,ite_true]
  have hz : Bag.slice K (stepAt L i b*x) = ∅ := not_nonempty_iff_eq_empty.mp (mt (mem_support L).mpr h)
  simp only [h,ite_false,hz]
  simp [entries]

lemma cell_bound (J : Finset Q) (K : Finset (Point L M)) :
    (∑ v ∈ K, induced (edge L J) K v) ≤
      ∑ x ∈ support L K, price L J (Fintype.card M) (Bag.slice K x) := by
  let f (p : Atlas L M × I × M) := charge L J K p.1 p.2.1 p.2.2
  rw [sum_arcs]
  calc
    _ ≤ ∑ p ∈ arcs L (support L K), (f p + f (reverse L p)) := by
      exact sum_le_sum fun _ _ => charge_edge _ _ _ _ _ _
    _ = 2 * ∑ p ∈ arcs L (support L K), f p := by
      rw [sum_add_distrib,reverse_sum,two_mul]
    _ ≤ 2 * ∑ p ∈ support L K ×ˢ ((univ : Finset I) ×ˢ nonid M), f p :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => charge_nonneg _ _ _ _ _ _)) (by norm_num)
    _ ≤ _ := by
      rw [sum_product,mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [sum_product]
      exact charge_sum L J K x

lemma cell_transfer (J : Finset Q) (K : Finset (Point L M)) :
    (∑ v ∈ K, induced (edge L J) K v) ≤ ∑ v ∈ K, Bag.value (price L J (Fintype.card M)) K v := by
  refine (cell_bound L J K).trans_eq ?_
  rw [sum_bags]
  exact sum_congr rfl fun x hx => (Bag.value_bag _ K x ((mem_support L).mp hx)).symm

end Layer

end FiberBound
