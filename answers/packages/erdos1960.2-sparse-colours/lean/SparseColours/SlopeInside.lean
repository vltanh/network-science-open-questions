module

public import SparseColours.SlopeCompare

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ.Slope

open Filter Topology
open Real (sqrt exp)

variable {n q m i k : ℕ} {θ p t v B : ℝ}

/-- Evaluate a function of a binomial draw count. -/
def thin (p : ℝ) (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => F 0
  | m+1 => p * thin p (fun i => F (i+1)) m + (1-p) * thin p F m

lemma thin_avg {A : Type} [Fintype A] (F : A → ℕ → ℝ) (m : ℕ) :
    avg (fun a => thin p (F a) m) = thin p (fun i => avg (fun a => F a i)) m := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih => simp only [thin,avg_add,mul_avg,ih]

lemma thin_x (hn : 2 ≤ n) (F : Graph (Side n) → ℝ) (m : ℕ) (w : State n) :
    mix θ (fun u => F u.x) m w = thin ((1-θ)/2) (fun i => draws F i w.x) m := by
  have := inside_nonempty hn
  have := between_nonempty hn
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    rw [mix,step,thin]
    simp only [ih,put,Sum.elim_inl,Sum.elim_inr,avg_const,thin_avg,draws]
    ring

lemma thin_y (hn : 2 ≤ n) (F : Graph (Side n) → ℝ) (m : ℕ) (w : State n) :
    mix θ (fun u => F u.y) m w = thin ((1-θ)/2) (fun i => draws F i w.y) m := by
  have := inside_nonempty hn
  have := between_nonempty hn
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    rw [mix,step,thin]
    simp only [ih,put,Sum.elim_inl,Sum.elim_inr,avg_const,thin_avg,draws]
    ring

lemma thin_quad (hp : 0 ≤ p) (hp' : p ≤ 1) (hv : 0 < v) {F : ℕ → ℝ}
    (h : ∀ i, F i ≤ B + ((i:ℝ)-t)^2/v) (m : ℕ) :
    thin p F m ≤ B + (((m:ℝ)*p-t)^2 + m)/v := by
  induction m generalizing F t with
  | zero => simpa [thin] using h 0
  | succ m ih =>
    have h₁ (i : ℕ) : F (i+1) ≤ B + ((i:ℝ)-(t-1))^2/v := by
      rw [show (i:ℝ)-(t-1) = ↑(i+1) - t by push_cast; ring]
      exact h _
    rw [thin,Nat.cast_succ]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih h₁) hp)
      (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr hp'))).trans ?_
    field_simp
    linarith only [sq_nonneg p,hp']


variable (q : ℕ) [NeZero q]

def ordinary (q : ℕ) [NeZero q] (n m : ℕ) : ℝ :=
  draws (value q) m (0 : Graph (Fin n))

lemma ordinary_step (hn : 2 ≤ n) (i : ℕ) :
    ordinary q n i ≤ ordinary q n (i+1) ∧ ordinary q n (i+1) ≤ ordinary q n i + 1 := by
  have := inside_nonempty hn
  unfold ordinary
  rw [draws_succ]
  constructor
  · refine draws_le (fun g => ?_) _ _
    rw [← avg_const (A:=Inside n) (value q g)]
    refine avg_le fun e => ?_
    exact Nat.cast_le.mpr (opt_mono q (Multiset.le_cons_self _ _))
  · rw [← draws_const 1 i (0 : Graph (Fin n)),← draws_add]
    refine draws_le (fun g => ?_) _ _
    rw [← avg_const (A:=Inside n) (value q g + 1)]
    refine avg_le fun e => ?_
    unfold value
    exact_mod_cast opt_succ q g e

lemma ordinary_quad (hn : 2 ≤ n) (hv : 0 < v) (ht : t ≤ k+1) (i : ℕ) :
    ordinary q n i ≤ ordinary q n k + 1 + v + ((i:ℝ)-t)^2/v := by
  rcases le_total i k with hi | hi
  · have h := monotone_nat_of_le_succ (f:=ordinary q n) (fun j => (ordinary_step q hn j).1) hi
    linarith only [h,hv,div_nonneg (sq_nonneg ((i:ℝ)-t)) hv.le]
  have hh : Antitone (fun j : ℕ => ordinary q n j - j) := by
    apply antitone_nat_of_succ_le
    intro j
    rw [Nat.cast_succ]
    linarith only [(ordinary_step q hn j).2]
  have hv' : (i:ℝ)-t ≤ v + ((i:ℝ)-t)^2/v := by
    field_simp
    linarith only [sq_nonneg ((i:ℝ)-t-v),sq_nonneg ((i:ℝ)-t),sq_nonneg v]
  linarith only [hh hi,ht,hv']

lemma ordinary_thin (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : (m:ℝ)*p ≤ k+1) :
    thin p (ordinary q n) m ≤ ordinary q n k + 1 + sqrt n + m / sqrt n := by
  have h := thin_quad hp hp' (show 0 < sqrt n by positivity)
    (ordinary_quad q hn (v:=sqrt n) (by positivity) ht) m
  simpa using h

lemma value_card (g : Graph (Fin n)) : value q g ≤ g.card := by
  unfold value
  rw [Nat.cast_le]
  induction g using Multiset.induction_on with
  | empty =>
    have h := opt_le q (0 : Graph (Fin n)) (fun _ => 0)
    simpa [cost] using h
  | cons e g ih =>
    rw [Multiset.card_cons]
    exact (opt_succ q g e).trans (Nat.succ_le_succ ih)

lemma ordinary_low (hn : 2 ≤ n) (m r : ℕ) :
    (r:ℝ) * (1 - iidGood q n r m) ≤ ordinary q n m := by
  have := inside_nonempty hn
  unfold iidGood ordinary
  rw [← draws_const 1 m (0 : Graph (Fin n)),← draws_sub,← draws_mul]
  refine draws_le (fun g => ?_) _ _
  unfold feasible value
  split
  · simp
  · simp only [sub_zero,mul_one]
    exact Nat.cast_le.mpr (by omega)

lemma ordinary_high (hn : 2 ≤ n) (m r : ℕ) :
    ordinary q n m ≤ r + (m:ℝ) * (1 - iidGood q n r m) := by
  have := inside_nonempty hn
  let F := fun g : Graph (Fin n) => min (value q g) (m:ℝ)
  have he : ordinary q n m = draws F m 0 := by
    refine draws_congr _ _ fun g hg => ?_
    simp only [Multiset.card_zero,zero_add] at hg
    exact (min_eq_left ((value_card q g).trans_eq (by rw [hg]))).symm
  rw [he,iidGood,← draws_const 1 m (0 : Graph (Fin n)),← draws_sub,← draws_mul,
    ← draws_const (r:ℝ) m (0 : Graph (Fin n)),← draws_add]
  refine draws_le (fun g => ?_) _ _
  unfold F feasible value
  split
  · simp only [sub_self,mul_zero,add_zero]
    exact (min_le_left _ _).trans (Nat.cast_le.mpr (by assumption))
  · simp only [sub_zero,mul_one]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))


end SparseColours.Occ.Slope
