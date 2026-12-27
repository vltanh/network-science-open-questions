module

public import DimerLimit.Marginals

@[expose] public section

open Finset

namespace DimerLimit

open Real

variable {V : Type*} {G M N : Edges V} {S e : Finset V}
    {x y z w b : Finset V → ℝ} {L : ℝ} {F H : Finset (Edges V)}
variable {a m : ℕ} {I : Type*} {c : Finset V → I} {r : I → ℝ}
variable [DecidableEq V] {k : ℕ}

noncomputable def radius (k : ℕ) : ℝ := (((2 : ℕ) : ℝ)^k)⁻¹

noncomputable def shrink (a k : ℕ) (x : Finset V → ℝ) (e : Finset V) :=
  (1 - radius k) * x e + radius k * radius (a+2)

theorem radius_pos (k) : 0 < radius k := by unfold radius; positivity

theorem radius_pow (k) : (2:ℝ)^k * radius k = 1 :=
  mul_inv_cancel₀ (by positivity)

theorem radius_one (k) : radius k ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem Degree.increase (d : Degree G a) (l : a ≤ k) : Degree G k :=
  fun v => (d v).trans (pow_le_pow_right₀ (by norm_num) l)

theorem Degree.reserve (d : Degree G a) (v : V) :
    (3:ℝ)/4 ≤ slack G (fun _ => radius (a+2)) v := by
  simp only [slack,sum_const,nsmul_eq_mul]
  have c := mul_le_mul_of_nonneg_right (d v) (radius_pos (a+2)).le
  have p := radius_pow (a+2)
  rw [pow_add] at p
  linarith [radius_pos (a+2)]

theorem Degree.odd_reserve (d : Degree G a) (g : Pairs G) (S : Finset V)
    (n : 3 ≤ #S) :
    2 ≤ (#S : ℝ) - 2 * ∑ _ ∈ inside G S, radius (a+2) := by
  let q : Finset V → ℝ := fun _ => radius (a+2)
  rw [← defect_eq g q]
  have h : (2:ℝ) ≤ ∑ v ∈ S, slack G q v := by
    refine le_trans ?_ (sum_le_sum fun v (_ : v ∈ S) => d.reserve v)
    simp only [sum_const,nsmul_eq_mul]
    linarith [show (3:ℝ) ≤ #S by exact_mod_cast n]
  refine h.trans (le_add_of_nonneg_right ?_)
  apply sum_nonneg
  intro e he
  unfold crossing q
  split
  · exact (radius_pos _).le
  · exact le_rfl

omit [DecidableEq V] in
theorem shrink_sum (a k : ℕ) (x : Finset V → ℝ) (M : Edges V) :
    (∑ e ∈ M, shrink a k x e) = (1-radius k) * (∑ e ∈ M, x e) +
      radius k * (∑ _ ∈ M, radius (a+2)) := by
  simp only [shrink,sum_add_distrib,mul_sum]

theorem shrink_deep (g : Pairs G) (d : Degree G a) (hx : Edmonds G x) (k : ℕ) :
    Deep G (a+2+k) (shrink a k x) := by
  have p := (radius_pos k).le
  have q := sub_nonneg.mpr (radius_one k)
  have eq : (2:ℝ)^(a+2+k) * (radius k * radius (a+2)) = 1 := by
    rw [pow_add,mul_comm (radius k),mul_mul_mul_comm,radius_pow,radius_pow,one_mul]
  have small : radius (a+2) ≤ (3:ℝ)/4 := by
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 2 ≤ a+2 by omega)
    have m := mul_le_mul_of_nonneg_right h (radius_pos (a+2)).le
    rw [radius_pow] at m
    linarith
  refine ⟨?_,?_,?_⟩
  · intro e he
    rw [← eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_left (mul_nonneg q (hx.1 _ he))
  · intro v
    rw [← eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have r := d.reserve v
    unfold slack at r ⊢
    rw [shrink_sum]
    linarith [mul_le_mul_of_nonneg_left (hx.2.1 v) q,mul_le_mul_of_nonneg_left
      (small.trans r) p]
  · intro S n odd
    have r := d.odd_reserve g S (by omega)
    have l : 1 + radius k * radius (a+2) ≤
        (#S : ℝ) - 2 * (∑ e ∈ inside G S, shrink a k x e) := by
      rw [shrink_sum]
      have row := hx.2.2 S odd
      push_cast at row
      linarith [mul_le_mul_of_nonneg_left row q,mul_le_mul_of_nonneg_left r p,
        mul_le_mul_of_nonneg_left (radius_one (a+2)) p]
    have h := mul_le_mul_of_nonneg_left l (show 0 ≤ (2:ℝ)^(a+2+k) by positivity)
    rwa [mul_add,mul_one,eq] at h

omit [DecidableEq V] in
theorem ConstantOn.shrink (h : ConstantOn G c x) (a k : ℕ) :
    ConstantOn G c (DimerLimit.shrink a k x) := by
  intro e he f hf eq
  simp only [DimerLimit.shrink,h e he f hf eq]

theorem Edmonds.edge (h : Edmonds G x) (g : Pairs G) (he : e ∈ G) : x e ≤ 1 := by
  obtain ⟨u,c⟩ := card_pos.mp (show 0 < #e by rw [g _ he]; decide)
  refine le_trans ?_ (h.2.1 u)
  apply single_le_sum (fun i hi => h.1 _ (incident_subset hi))
  exact mem_filter.mpr ⟨he,c⟩

theorem shrink_error (h : Edmonds G x) (g : Pairs G) (a k : ℕ) :
    (∑ e ∈ G, |shrink a k x e - x e|) ≤ (#G : ℝ) * radius k := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum ?_
  intro e he
  have l := h.1 e he
  have u := h.edge g he
  unfold shrink
  rw [show (1-radius k)*x e + radius k*radius (a+2) - x e =
    radius k * (radius (a+2)-x e) by ring,abs_mul,abs_of_pos (radius_pos k)]
  apply mul_le_of_le_one_right (radius_pos k).le
  rw [abs_le]
  constructor <;> linarith [radius_one (a+2),radius_pos (a+2)]

end DimerLimit
