module

public import SparseColours.NoRepeatTail

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {m : ℕ} {q : ℕ} [NeZero q] {t : ℝ}

lemma iid_init {E : Type} [Fintype E] [Nonempty E] (f : (Fin m → E) → ℝ) :
    avg (fun ω : Fin (m+1) → E => f (Fin.init ω)) = avg f := by
  rw [avg_equiv _ (Fin.snocEquiv (fun _ : Fin (m+1) => E))]
  have hp : 0 < (Fintype.card E:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Fin.snocEquiv_apply,Fin.init_snoc,avg,Fintype.card_prod,Nat.cast_mul,
    Fintype.sum_prod_type,sum_const,nsmul_eq_mul,card_univ]
  field_simp

lemma activity_le (r : ℕ) (x : Graph V) : activity q r x ≤ 1 := by
  rw [active_at]
  split
  · exact fraction_le_one _ _
  · exact zero_le_one

def pathExp (q : ℕ) [NeZero q] (r : ℕ) (t : ℝ) (ω : Fin m → Pair V) :=
  Real.exp (t * total (activity q r) 0 ω)

lemma pathExp_mono (r : ℕ) (ω : Fin m → Pair V) :
    Monotone (fun t => pathExp q r t ω) := fun _ _ h => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => activity_nonneg _ _ _))

lemma pathExp_step (r : ℕ) (ht : 0 ≤ t) (ω : Fin (m+1) → Pair V) :
    pathExp q r t ω ≤ pathExp q r t (Fin.init ω) +
      Real.exp (t * ((m:ℝ)+2)) * feasible q r (lastGraph 0 ω) := by
  by_cases h : opt q (lastGraph 0 ω) ≤ r
  · rw [feasible,ite_eq_left h,mul_one]
    refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ ht
    unfold total
    refine (sum_le_sum (fun i _ => activity_le r (history 0 ω i))).trans ?_
    simp
    linarith
  · have he : activity q r (lastGraph 0 ω) = 0 := by simp [activity,feasible,h]
    rw [pathExp,total_snoc,he,add_zero,feasible,ite_eq_right h,mul_zero,add_zero]
    exact le_rfl

omit [NeZero q] in
lemma attenuate (ht : 2*t ≤ slope q) (m : ℕ) :
    Real.exp (t*((m:ℝ)+2)) * Real.exp (-(slope q) * ((m+1:ℕ):ℝ)) ≤
      Real.exp (-t) ^ m := by
  rw [← Real.exp_add,← Real.exp_natCast_mul,Real.exp_le_exp,Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (m:ℝ)+1)]

lemma uniform_series {s C : ℝ} (hs : 0 < s) {f : ℕ → ℝ} {L K : ℕ}
    (h : ∀ m ≤ L, m ≤ K → f m ≤ C)
    (h' : ∀ m < L, K ≤ m → f (m+1) ≤ f m + Real.exp (-s)^m) :
    f L ≤ C + 1/(1-Real.exp (-s)) := by
  let z := Real.exp (-s)
  have hz : 0 < z := Real.exp_pos _
  have hd : 0 < 1-z := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hn (m : ℕ) (hm : m ≤ L) : f m ≤ C + (1-z^m)/(1-z) := by
    induction m with
    | zero => simpa using h 0 (by omega) (by omega)
    | succ m ih =>
      by_cases hk : m+1 ≤ K
      · exact (h _ hm hk).trans (le_add_of_nonneg_right (div_nonneg
          (sub_nonneg.mpr (pow_le_one₀ hz.le (by linarith))) hd.le))
      refine (h' m hm (by omega)).trans ((add_le_add (ih (by omega)) le_rfl).trans_eq ?_)
      change C + (1-z^m)/(1-z) + z^m = _
      rw [pow_succ]
      field_simp
      ring
  exact (hn L le_rfl).trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_self _ (pow_nonneg hz.le _)) hd.le))


theorem uniform_occupation (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ t B : ℝ, 0 < t ∧ 0 < B ∧ ∀ {V : Type} [Fintype V], 2*q ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      (∀ L : ℕ, avg (fun ω : Fin L → Pair V =>
        Real.exp (t * total (activity q r) 0 ω)) ≤ B) ∧
      (∀ L : ℕ, L ≤ (Fintype.card V).choose 2 → avg (fun ω : Fresh V L =>
        Real.exp (t * total (activity q r) 0 ω.val)) ≤ B) := by
  let Γ := longCap q R
  obtain ⟨a,ha,h⟩ := exponential_occupation Γ
  let t := min a (slope q/2)
  have ht : 0 < t := lt_min ha (half_pos (slope_pos q))
  have hta : t ≤ a := min_le_left _ _
  have hs : 2*t ≤ slope q := by unfold t; linarith only [min_le_right a (slope q/2)]
  have hn1 : 0 < 1-Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hp : 1 ≤ penalty Γ := Real.one_le_exp_iff.mpr (by positivity)
  have hp' : 0 < penalty Γ := Real.exp_pos _
  refine ⟨t,penalty Γ * 2 + 1/(1-Real.exp (-t)),ht,by positivity,?_⟩
  intro V _ hn r hr
  have hn' : 2 ≤ Fintype.card V := by omega
  have := pair_nonempty hn'
  have cut (m : ℕ) (hm : m ≤ Γ * Fintype.card V) :
      avg (fun ω : Fin m → Pair V => pathExp q r t ω) ≤ 2 :=
    (avg_le (fun ω : Fin m → Pair V => pathExp_mono (q:=q) r ω hta)).trans
      (h hn' q hq r m hm)
  constructor
  · intro L
    refine uniform_series (K:=Γ * Fintype.card V)
      (f:=fun l => avg (fun ω : Fin l → Pair V => pathExp q r t ω)) ht
      (fun m _ hm => (cut m hm).trans (le_mul_of_one_le_left (by norm_num) hp)) ?_
    intro m _ hm
    refine (avg_le (fun ω : Fin (m+1) → Pair V => pathExp_step (q:=q) r ht.le ω)).trans ?_
    rw [avg_add,mul_avg,iid_init (pathExp q r t)]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (full_tail q hn hr
      (Nat.le_succ_of_le hm)) (Real.exp_pos _).le).trans (attenuate hs m))
  · intro L hL
    refine uniform_series (K:=Γ * Fintype.card V)
      (f:=fun l => avg (fun ω : Fresh V l => pathExp q r t ω.val)) ht ?_ ?_
    · intro m hml hm
      exact (fresh_avg hn' hm (hml.trans hL) (fun _ => (Real.exp_pos _).le)).trans
        (mul_le_mul_of_nonneg_left (cut m hm) hp'.le)
    · intro m hml hm
      refine (avg_le (fun ω : Fresh V (m+1) => pathExp_step (q:=q) r ht.le ω.val)).trans ?_
      rw [avg_add,mul_avg]
      refine add_le_add ?_ ((mul_le_mul_of_nonneg_left
        (full_fresh_tail q hn hr (Nat.le_succ_of_le hm) (hml.trans_le hL))
        (Real.exp_pos _).le).trans (attenuate hs m))
      exact (avg_shorten (hml.trans_le hL) (fun ω => pathExp q r t ω.val)).le

end SparseColours.Occ
