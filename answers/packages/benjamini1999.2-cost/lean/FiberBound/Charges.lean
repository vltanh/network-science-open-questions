module

public import FiberBound.Adjacency

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Incidence

variable {Q : Type}

variable [Fintype Q] [Nonempty Q]

def select (J : Finset Q) (C : Finset (Equiv.Perm Q)) : Q :=
  (exists_max_image univ (count J C) univ_nonempty).choose

def most (J : Finset Q) (C : Finset (Equiv.Perm Q)) : ℝ := count J C (select J C)

lemma count_le_most (J : Finset Q) (C : Finset (Equiv.Perm Q)) (i : Q) :
    count J C i ≤ most J C :=
  (exists_max_image univ (count J C) univ_nonempty).choose_spec.2 i (mem_univ _)

lemma most_le (J : Finset Q) (C : Finset (Equiv.Perm Q)) :
    most J C ≤ C.card := count_le _ _ _

lemma most_width (J : Finset Q) (C : Finset (Equiv.Perm Q)) :
    most J C ≤ width J := count_width _ _ _

lemma most_nonneg (J : Finset Q) (C : Finset (Equiv.Perm Q)) :
    0 ≤ most J C := count_nonneg _ _ _

variable {M : Type} [Group M]

/-- For each non-root bag, charge only its incident point towards the root. -/
def charge (J : Finset Q) (K : Finset (Flag M Q)) (x : Bags M Q) (i : Q) (b : M) : ℝ :=
  if prior x = some i then
    most J (occupied K x)^2/2 +
      (if prior (hop i b * x) ≠ some i then width J * (occupied K x).card else 0)
  else 0

lemma charge_nonneg (J : Finset Q) (K : Finset (Flag M Q)) (x : Bags M Q) (i : Q) (b : M) :
    0 ≤ charge J K x i b := by
  have hw : 0 ≤ width J := by unfold width; positivity
  unfold charge
  split_ifs <;> positivity

lemma charge_edge (J : Finset Q) (K : Finset (Flag M Q)) (x : Bags M Q) (i : Q) (b : M)
    (hb : b ≠ 1) :
    count J (occupied K x) i * count J (occupied K (hop i b*x)) i ≤
      charge J K x i b + charge J K (hop i b*x) i b⁻¹ := by
  let A := occupied K x
  let B := occupied K (hop i b*x)
  have hu := count_le_most J A i
  have hv := count_le_most J B i
  have ha := count_nonneg J A i
  have hb' := count_nonneg J B i
  unfold charge
  rw [hop_cancel]
  by_cases hx : prior x = some i
  · by_cases hy : prior (hop i b*x) = some i
    · simp only [hx,hy,ne_eq,not_true_eq_false,ite_false,ite_true]
      change count J A i * count J B i ≤ most J A ^ 2 / 2 + 0 + (most J B ^ 2 / 2 + 0)
      nlinarith [mul_le_mul hu hv hb' (most_nonneg _ _),sq_nonneg (most J A - most J B)]
    · simp only [hx,hy,ne_eq,not_false_eq_true,ite_false,ite_true]
      have h := mul_le_mul (count_le J A i) (count_width J B i) hb' (Nat.cast_nonneg _)
      refine h.trans ?_
      change (A.card:ℝ)*width J ≤ most J A ^ 2 / 2 + width J * A.card + 0
      nlinarith [sq_nonneg (most J A)]
  · have hy := prior_step hx hb
    simp only [hx,hy,ne_eq,not_false_eq_true,ite_false,ite_true]
    have h := mul_le_mul (count_width J A i) (count_le J B i) hb' (ha.trans (count_width _ _ _))
    refine h.trans ?_
    change width J * B.card ≤ 0 + (most J B ^ 2 / 2 + width J * B.card)
    nlinarith [sq_nonneg (most J B)]

variable [Fintype M]

def budget (J : Finset Q) (C : Finset (Equiv.Perm Q)) (m : ℕ) : ℝ :=
  (m-1:ℝ) * most J C ^ 2 + 2 * width J * C.card

lemma charge_sum (J : Finset Q) (K : Finset (Flag M Q)) (x : Bags M Q) :
    2 * (∑ i : Q, ∑ b ∈ nonid M, charge J K x i b) ≤
      budget J (occupied K x) (Fintype.card M) := by
  have hm : 1 ≤ (Fintype.card M:ℝ) := by exact_mod_cast (Fintype.card_pos (α := M))
  have hw : 0 ≤ width J := by unfold width; positivity
  cases hx : prior x with
  | none =>
    simp [charge,hx,budget]
    exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity)
  | some j =>
    rw [sum_eq_single j]
    · simp only [charge,hx,ite_true,sum_add_distrib,sum_const,nsmul_eq_mul,card_nonid,
        ← sum_filter,budget]
      let S := (nonid M).filter fun b => prior (hop j b*x) ≠ some j
      have he : S.card ≤ 1 := card_le_one.mpr (fun _ ha _ hb =>
        unique_parent (mem_filter.mp ha).2 (mem_filter.mp hb).2)
      have he' : (S.card:ℝ) ≤ 1 := by exact_mod_cast he
      dsimp [S] at he'
      nlinarith [mul_le_mul_of_nonneg_right he'
        (mul_nonneg hw (Nat.cast_nonneg (occupied K x).card))]
    · intro i _ hi
      simp [charge,hx,Ne.symm hi]
    · simp

def arcs (A : Finset (Bags M Q)) :=
  (A ×ˢ ((univ : Finset Q) ×ˢ nonid M)).filter
    fun p => hop p.2.1 p.2.2 * p.1 ∈ A

def reverse (p : Bags M Q × Q × M) : Bags M Q × Q × M :=
  (hop p.2.1 p.2.2 * p.1,p.2.1,p.2.2⁻¹)

omit [Nonempty Q] in
lemma reverse_sum (A : Finset (Bags M Q)) (f : Bags M Q × Q × M → ℝ) :
    (∑ p ∈ arcs A, f (reverse p)) = ∑ p ∈ arcs A, f p := by
  have hm (p : Bags M Q × Q × M) (h : p ∈ arcs A) : reverse p ∈ arcs A := by
    obtain ⟨x,i,b⟩ := p
    simp [arcs] at h
    simp [arcs,reverse,h]
  exact sum_bij' (fun p _ => reverse p) (fun p _ => reverse p) hm hm
    (fun p _ => by simp [reverse]) (fun p _ => by simp [reverse]) (fun _ _ => rfl)

omit [Nonempty Q] in
lemma sum_arcs (J : Finset Q) (K : Finset (Flag M Q)) :
    (∑ v ∈ K, induced (joined J) K v) =
      ∑ p ∈ arcs (support K), count J (occupied K p.1) p.2.1 *
        count J (occupied K (reverse p).1) p.2.1 := by
  rw [degree_sum,arcs,sum_filter,sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  by_cases h : hop i b*x ∈ support K
  · simp only [reverse,h,ite_true]
  have hz : occupied K (hop i b*x) = ∅ := not_nonempty_iff_eq_empty.mp (mt mem_support.mpr h)
  simp only [h,ite_false,hz]
  simp [count,uses]

lemma cell_bound (J : Finset Q) (K : Finset (Flag M Q)) :
    (∑ v ∈ K, induced (joined J) K v) ≤
      ∑ x ∈ support K, budget J (occupied K x) (Fintype.card M) := by
  let f (p : Bags M Q × Q × M) := charge J K p.1 p.2.1 p.2.2
  rw [sum_arcs]
  calc
    _ ≤ ∑ p ∈ arcs (support K), (f p + f (reverse p)) := by
      refine sum_le_sum fun p hp => charge_edge _ _ _ _ _ ?_
      exact mem_nonid.mp (mem_product.mp (mem_product.mp (mem_filter.mp hp).1).2).2
    _ = 2 * ∑ p ∈ arcs (support K), f p := by
      rw [sum_add_distrib,reverse_sum,two_mul]
    _ ≤ 2 * ∑ p ∈ support K ×ˢ ((univ : Finset Q) ×ˢ nonid M), f p :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => charge_nonneg _ _ _ _ _)) (by norm_num)
    _ ≤ _ := by
      rw [sum_product,mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [sum_product]
      exact charge_sum J K x

lemma finite_bound (J : Finset Q) :
    ((Fintype.card M+1:ℝ)*width J) ∈ upperBounds (finiteScores (joined (M := M) J)) := by
  rintro _ ⟨K,hK,rfl⟩
  rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr hK)]
  have hk : (K.card:ℝ) = ∑ x ∈ support K, ((occupied K x).card:ℝ) := by
    simpa using sum_bags K (fun _ => 1)
  rw [hk,mul_sum]
  refine (cell_bound J K).trans (sum_le_sum fun x _ => ?_)
  have hm : 1 ≤ (Fintype.card M:ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
  have hz := mul_le_mul (most_width J (occupied K x)) (most_le J (occupied K x))
    (most_nonneg _ _) ((most_nonneg J (occupied K x)).trans (most_width _ _))
  unfold budget
  nlinarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hm)]

end Incidence

end FiberBound
