module

public import CliqueSubdivisions.ArmsFront

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {Ω I V α : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [DecidableEq α]
variable {H : Finset Ω} {R U : Finset I} {M : Ω → I → I}
variable {f : I → V} {root : α → I} {L : V → Option α} {F : α → Finset I}
variable {D b B A T t τ r : ℕ} {q c : ℝ}

def price (b n τ : ℕ) (q c : ℝ) := c + ((b:ℝ)+n*q)/τ

private lemma price_one (h : τ ≤ b) (ht : 0 < τ) (hq : 0 ≤ q) (hc : 0 ≤ c) (n : ℕ) :
    1 ≤ price b n τ q c := by
  unfold price
  refine le_add_of_nonneg_of_le hc ?_
  rw [one_le_div (by positivity)]
  exact le_add_of_le_of_nonneg (by exact_mod_cast h) (by positivity)

omit [Fintype I] in
private lemma price_average {i : I} (hU : U ⊆ R.erase i) (hτ : 0 < τ)
    (hcost : (((R.erase i).card:ℝ) - U.card) ≤ (R.erase i).card * q)
    (b n : ℕ) (c : ℝ) :
    (∑ j ∈ R.erase i, price (b + if j ∈ U then 0 else 1) n τ q c) ≤
      (R.erase i).card * price b (n+1) τ q c := by
  have hs : (∑ j ∈ R.erase i, ((if j ∈ U then 0 else 1 : ℕ):ℝ)) =
      ((R.erase i).card:ℝ) - U.card := by
    rw [← Nat.cast_sum, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one,
      ← Nat.cast_sub (card_le_card hU),← card_sdiff_of_subset hU]
    congr 2
    ext j
    simp
  have he (j : I) :
      price (b + if j ∈ U then 0 else 1) n τ q c =
        price b n τ q c + ((if j ∈ U then 0 else 1 : ℕ):ℝ)/τ := by
    unfold price
    rw [Nat.cast_add]
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_const,nsmul_eq_mul]
  have hs' : (∑ j ∈ R.erase i, ((if j ∈ U then 0 else 1 : ℕ):ℝ) / τ) =
      (((R.erase i).card:ℝ) - U.card) / τ := by
    simp only [div_eq_mul_inv,← sum_mul,hs]
  rw [hs']
  refine (add_le_add_right (div_le_div_of_nonneg_right hcost (by positivity)) _).trans_eq ?_
  unfold price
  push_cast
  ring

structure Budget (D A B T : ℕ) (q : ℝ) : Prop where
  room : 4*T+4 ≤ B
  exposure : 4 * (D:ℝ) * (A+(T:ℝ)) ≤ B * q
  nonneg : 0 ≤ q

structure Stage (D A B t : ℕ) (R U : Finset I) : Prop where
  remaining : R.card + 2*t = B
  free : B ≤ U.card + D*(A+t)

omit [Fintype I] in
lemma Stage.cost (h : Stage D A B t R U) (hb : Budget D A B T q)
    (ht : t ≤ T) {i : I} (hi : i ∈ R) :
    0 < (R.erase i).card ∧ ((R.erase i).card:ℝ) - U.card ≤ (R.erase i).card * q := by
  have hr := h.remaining
  have h₁ := card_erase_of_mem hi
  have h₂ := hb.room
  have h₃ : B ≤ 4 * (R.erase i).card := by omega
  have h₄ : (R.erase i).card ≤ U.card + D*(A+T) := by
    have := Nat.mul_le_mul_left D (Nat.add_le_add_left ht A)
    have := h.free
    omega
  have hu : ((R.erase i).card:ℝ) ≤ (U.card:ℝ) + D*((A:ℝ)+T) := by exact_mod_cast h₄
  have hv : (B:ℝ)*q ≤ (4*(R.erase i).card:ℝ)*q :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h₃) hb.nonneg
  exact ⟨by omega,by linarith only [hu,hv,hb.exposure]⟩

omit [Fintype I] in
lemma Stage.succ (h : Stage D A B t R U) {i j : I} (hi : i ∈ R) (hj : j ∈ R.erase i)
    {U' : Finset I} (hu : U.card ≤ U'.card + D) :
    Stage D A B (t+1) (rest R i j) U' := by
  constructor
  · have := rest_card hi hj
    have := h.remaining
    omega
  rw [← add_assoc,Nat.mul_succ]
  have := h.free
  omega

def Finish (D A B : ℕ) (f : I → V) (root : α → I) (M : Ω → I → I)
    (E : Ω → Prop) (t r : ℕ) (c : ℝ) : Prop :=
  ∀ {H R U L F}, Ready D f root M H R U L F → Stage D A B t R U →
    (∀ a, r ≤ (F a).card) → mass H E ≤ H.card * c

/-- Run a schedule, charging one unit of the stopping budget for each occupied mate. -/
lemma run {E : Ω → Prop} (hb : Budget D A B T q)
    (hτ : 0 < τ) (hc : 0 ≤ c) (plan : List α)
    (h : Ready D f root M H R U L F) (hS : Stage D A B t R U)
    (ht : t + plan.length ≤ T)
    (hlive : ∀ a, 3*τ ≤ (F a).card + 3*b + 2)
    (hgoal : ∀ a, r + 3*(τ-1) ≤ (F a).card + 3*b + plan.count a)
    (hfinish : Finish D A B f root M E (t + plan.length) r c) :
    mass H E ≤ H.card * price b plan.length τ q c := by
  induction plan generalizing H R U L F t b with
  | nil =>
    by_cases he : τ ≤ b
    · exact (mass_le _ _).trans (le_mul_of_one_le_right (by positivity)
        (price_one he hτ hb.nonneg hc _))
    have h' := hfinish h hS (fun a => by
      have ha := hgoal a
      rw [List.count_nil] at ha
      omega)
    exact h'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (by have := hb.nonneg; positivity)) (by positivity))
  | cons a plan ih =>
    by_cases he : τ ≤ b
    · exact (mass_le _ _).trans (le_mul_of_one_le_right (by positivity)
        (price_one he hτ hb.nonneg hc _))
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (F a).card by have := hlive a; omega)
    have hiR := h.live a hi
    have hiU := disjoint_left.mp (h.apart a) hi
    obtain ⟨hr,hcost⟩ := hS.cost hb (by omega) hiR
    rw [List.length_cons]
    refine h.law.bound hiR hr E
      (fun j => price (b + if j ∈ U then 0 else 1) plan.length τ q c) ?_
      (price_average (subset_erase.mpr ⟨h.sub,hiU⟩) hτ hcost b plan.length c)
    intro j hj
    obtain ⟨U',L',F',h',hU,hF⟩ := h.step hi hj
    refine ih h' (hS.succ hiR hj hU) (by simp at ht; omega) ?_ ?_ ?_
    · intro d
      have := hlive d
      have := hF d
      omega
    · intro d
      have ha := hgoal d
      have hf := hF d
      rw [List.count_cons] at ha
      by_cases hd : d = a
      · subst d
        simp only [beq_self_eq_true,ite_true] at ha hf
        omega
      simp only [beq_iff_eq,ite_eq_right hd,ite_eq_right (Ne.symm hd)] at ha hf
      omega
    rw [show t + 1 + plan.length = t + (a :: plan).length by simp; omega]
    exact hfinish

end

end CliqueSubdivisions.Arms
