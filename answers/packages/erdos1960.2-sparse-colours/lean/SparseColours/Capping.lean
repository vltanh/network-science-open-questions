module

public import SparseColours.Tail

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {L m : ℕ} {E : Type} [Fintype E]

def lastGraph (x : Multiset E) (ω : Fin L → E) := history x ω (Fin.last L)

def first (h : m ≤ L) (ω : Fin L → E) (i : Fin m) := ω (Fin.castLE h i)

omit [Fintype E] in
lemma last_succ (x : Multiset E) (ω : Fin (L+1) → E) :
    lastGraph x ω = lastGraph (ω 0 ::ₘ x) (Fin.tail ω) := by
  unfold lastGraph
  rw [history,show Fin.last (L+1) = (Fin.last L).succ from rfl,Fin.cons_succ]

lemma last_avg (F : Multiset E → ℝ) (x : Multiset E) (L : ℕ) :
    avg (fun ω : Fin L → E => F (lastGraph x ω)) = draws F L x := by
  induction L generalizing x with
  | zero => simp [lastGraph,history,draws]
  | succ L ih =>
    rw [avg_prepend,draws]
    simp only [last_succ,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.tail_cons,ih]

variable {F : Multiset E → ℝ}

omit [Fintype E] in
lemma length_le (ha : Antitone F) (x : Multiset E) (ω : Fin L → E) :
    total F x ω ≤ ((L:ℝ)+1) * F x := by
  induction L generalizing x with
  | zero => simp [total,history]
  | succ L ih =>
    rw [total_succ,Nat.cast_succ]
    have hh := (ih (ω 0 ::ₘ x) (Fin.tail ω)).trans
      (mul_le_mul_of_nonneg_left (ha (Multiset.le_cons_self x (ω 0))) (by positivity))
    linarith only [hh]

omit [Fintype E] in
lemma cap_total (ha : Antitone F) (hf : ∀ y, 0 ≤ F y)
    (h : m ≤ L) (x : Multiset E) (ω : Fin L → E) :
    total F x (first h ω) ≤ total F x ω ∧
      total F x ω ≤ total F x (first h ω) + L * F (lastGraph x (first h ω)) := by
  induction m generalizing L x with
  | zero =>
    have hh : total F x (first h ω) = F x := by simp [total,history]
    have he : F (lastGraph x (first h ω)) = F x := rfl
    rw [hh,he]
    constructor
    · cases L with
      | zero => simp [total,history]
      | succ L =>
        rw [total_succ]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hf _)
    · linarith only [length_le ha x ω]
  | succ m ih =>
    cases L with
    | zero => omega
    | succ L =>
      have hl : m ≤ L := by omega
      rw [total_succ,total_succ F x ω,last_succ,
        show first h ω 0 = ω 0 from rfl,
        show Fin.tail (first h ω) = first hl (Fin.tail ω) from rfl]
      have hh := ih hl (ω 0 ::ₘ x) (Fin.tail ω)
      refine ⟨add_le_add le_rfl hh.1,?_⟩
      rw [Nat.cast_succ]
      linarith only [hh.2,hf (lastGraph (ω 0 ::ₘ x) (first hl (Fin.tail ω)))]

lemma square_transfer {x y u c : ℝ} (hx : y ≤ x) (hy : x ≤ y + u) :
    (c - x)^2 ≤ 2 * (c - y)^2 + 2 * u^2 := by
  have hh : (x-y)^2 ≤ u^2 := pow_le_pow_left₀ (sub_nonneg.mpr hx)
    (sub_le_iff_le_add'.mpr hy) _
  linarith only [hh,sq_nonneg (c - y + (x-y))]


lemma center_le {I : Type} [Fintype I] [Nonempty I] (g : I → ℝ) (c : ℝ) :
    variance g ≤ avg (fun i => (c - g i)^2) := by
  rw [centered]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {Γ : ℕ} (q : ℕ) [NeZero q]

lemma fresh_variance (hn : 2 ≤ Fintype.card V) (hl : L ≤ Γ * Fintype.card V)
    (hL : L ≤ lengthAll V) (f : (Fin L → Pair V) → ℝ) :
    variance (fun ω : Fresh V L => f ω.val) ≤ penalty Γ * variance f := by
  have := pair_nonempty hn
  have := Fintype.card_pos_iff.mp (fresh_pos hL)
  refine (center_le _ (avg f)).trans ?_
  refine (fresh_avg hn hl hL (f:=fun ω => (avg f - f ω)^2) (fun _ => sq_nonneg _)).trans_eq ?_
  simp [centered]

lemma tail_center (hn : 2 ≤ Fintype.card V) (hl : m ≤ Γ * Fintype.card V)
    (hm : m ≤ L) (hL : L ≤ lengthAll V) (r : ℕ) :
    avg (fun ω : Fresh V L =>
        (avg (fun τ : Fin m → Pair V => total (feasible q r) 0 τ) -
          total (feasible q r) 0 ω.val)^2) ≤
      penalty Γ * (2 * variance (fun ω : Fin m → Pair V => total (feasible q r) 0 ω) +
        (2 * (L:ℝ)^2) * draws (feasible q r) m (0 : Graph V)) := by
  have := pair_nonempty hn
  let f := fun ω : Fin m → Pair V => total (feasible q r) 0 ω
  let g := fun ω : Fin m → Pair V => 2 * (avg f - f ω)^2 +
    (2 * (L:ℝ)^2) * feasible q r (lastGraph 0 ω)
  have hg (ω : Fin m → Pair V) : 0 ≤ g ω := add_nonneg
    (by positivity) (mul_nonneg (by positivity) (feasible_nonneg _ _ _))
  have h (ω : Fresh V L) : (avg f - total (feasible q r) 0 ω.val)^2 ≤ g (initial hm ω).val := by
    have hh := cap_total (feasible_anti q r) (feasible_nonneg q r) hm 0 ω.val
    refine (square_transfer (c:=avg f) hh.1 hh.2).trans_eq ?_
    have hz (x : Graph V) : feasible q r x ^ 2 = feasible q r x := by
      unfold feasible
      split <;> simp
    rw [mul_pow,hz,← mul_assoc (2:ℝ) ((L:ℝ)^2)]
    rfl
  refine (avg_le h).trans ?_
  rw [avg_initial hm hL (fun τ => g τ.val)]
  refine (fresh_avg hn hl (hm.trans hL) hg).trans_eq ?_
  unfold g
  rw [avg_add,mul_avg,mul_avg,centered,sub_self,last_avg]
  simp [f]

lemma tail_variance (hn : 2 ≤ Fintype.card V) (hl : m ≤ Γ * Fintype.card V)
    (hm : m ≤ L) (hL : L ≤ lengthAll V) (r : ℕ) :
    variance (fun ω : Fresh V L => total (feasible q r) 0 ω.val) ≤
      penalty Γ * (2 * variance (fun ω : Fin m → Pair V => total (feasible q r) 0 ω) +
        (2 * (L:ℝ)^2) * draws (feasible q r) m (0 : Graph V)) := by
  have := Fintype.card_pos_iff.mp (fresh_pos hL)
  exact (center_le _ _).trans (tail_center q hn hl hm hL r)

lemma ends_early {R : ℕ} (hq : 3 ≤ q)
    (hl : horizon q R * Fintype.card V < lengthAll V) {r : ℕ}
    (hr : r ≤ R * Fintype.card V) :
    (lengthAll V : ℝ)^2 *
      draws (feasible q r) (horizon q R * Fintype.card V) (0 : Graph V) ≤ 24 := by
  have hs : lengthAll V ≤ (Fintype.card V)^2 := Nat.choose_le_pow _ _
  have ht : 2*q ≤ Fintype.card V := by
    have h1 : 2*q ≤ horizon q R := by
      unfold horizon
      exact (by linarith : 2*q ≤ 4*q).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    by_contra! hh
    have hh' := Nat.mul_le_mul_right (Fintype.card V) (hh.le.trans h1)
    rw [sq] at hs
    omega
  refine (mul_le_mul_of_nonneg_left (improbable q ht hr) (sq_nonneg _)).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have he := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg (Fintype.card V)) 4
  norm_num [Nat.factorial] at he
  have hc : (lengthAll V:ℝ) ≤ (Fintype.card V:ℝ)^2 := by exact_mod_cast hs
  linarith only [he,pow_le_pow_left₀ (by positivity) hc 2]


theorem simple_variance (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      variance (fun ω : Fresh V ((Fintype.card V).choose 2) =>
        total (feasible q r) 0 ω.val) ≤ C * (Fintype.card V : ℝ) := by
  let Γ := horizon q R
  obtain ⟨C,hC,h⟩ := capped_variance Γ
  have hp : 0 < penalty Γ := Real.exp_pos _
  refine ⟨penalty Γ * (2*C*Γ+48),by positivity,?_⟩
  intro V _ hn r hr
  have hn' : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  rw [mul_assoc]
  by_cases hl : lengthAll V ≤ Γ * Fintype.card V
  · refine (fresh_variance hn hl le_rfl _).trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    refine (h hn q hq r _ hl).trans ?_
    have hh : (lengthAll V:ℝ) ≤ Γ * (Fintype.card V:ℝ) := by exact_mod_cast hl
    linarith only [hn',mul_le_mul_of_nonneg_left hh hC.le,
      mul_nonneg hC.le (mul_nonneg (Nat.cast_nonneg Γ) (Nat.cast_nonneg (Fintype.card V)))]
  · have hb : Γ * Fintype.card V < lengthAll V := lt_of_not_ge hl
    refine (tail_variance q hn (le_refl (Γ * Fintype.card V)) hb.le le_rfl r).trans
      (mul_le_mul_of_nonneg_left ?_ hp.le)
    have hv := h hn q hq r _ le_rfl
    rw [Nat.cast_mul] at hv
    have ht : (lengthAll V:ℝ)^2 *
        draws (feasible q r) (Γ * Fintype.card V) (0 : Graph V) ≤ 24 :=
      ends_early q hq hb hr
    linarith only [hv,ht,hn']

end SparseColours.Occ
