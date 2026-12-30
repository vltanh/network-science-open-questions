module

public import SparseColours.SlopeMix

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ.Slope

open Filter Topology
open Real (sqrt exp)

variable {n m q : ℕ} {θ : ℝ} {I : Type}

lemma total_avg {D : Type} [Fintype D] [Nonempty D] (f : D → ℝ) :
    ∑ d, f d = (Fintype.card D:ℝ) * avg f := by
  unfold avg
  rw [mul_inv_cancel_left₀ (by positivity)]

lemma total_pairs {V : Type} [Fintype V] [Nonempty (Pair V)] (f : V → I) :
    (∑ x, ∑ y, if f x = f y then (0:ℝ) else 1) =
      (Fintype.card V:ℝ) * (Fintype.card V-1:ℝ) * avg (separated f) := by
  rw [← pair_normalise,← total_avg]
  simpa [separated] using pair_total_diag (fun x y => if f x = f y then (0:ℝ) else 1)

def localProb (f : Whole n → I) : ℝ :=
  (avg (separated (f ∘ left (halves n))) + avg (separated (f ∘ right (halves n))))/2

def crossProb (f : Whole n → I) : ℝ := avg (fun uv => separated f (join uv))

lemma separation_eq (hn : 2 ≤ n) (f : Whole n → I) :
    (2*n-1:ℝ) * avg (separated f) = (n-1:ℝ) * localProb f + n * crossProb f := by
  have := inside_nonempty hn
  have := whole_nonempty hn
  have := between_nonempty hn
  have hc : (∑ u, ∑ v,
      if f (left (halves n) u) = f (right (halves n) v) then (0:ℝ) else 1) =
        (n:ℝ)^2 * crossProb f := by
    unfold crossProb
    rw [show (n:ℝ)^2 = (Fintype.card (Between n):ℝ) by simp [Between,Side,sq],
        ← total_avg,Fintype.sum_prod_type]
    rfl
  have hd : (∑ v, ∑ u,
      if f (right (halves n) v) = f (left (halves n) u) then (0:ℝ) else 1) =
        (n:ℝ)^2 * crossProb f := by
    rw [sum_comm]
    simpa only [eq_comm] using hc
  have he := total_pairs f
  rw [split_sum (halves n)] at he
  simp only [split_sum (halves n) (fun y => if _ = f y then (0:ℝ) else 1),sum_add_distrib,
    hc,hd] at he
  have hl := total_pairs (f ∘ left (halves n))
  have hr := total_pairs (f ∘ right (halves n))
  simp only [Function.comp_apply,Whole,Side,Fintype.card_fin,Nat.cast_add] at he hl hr
  apply mul_left_cancel₀ (show (2*n:ℝ) ≠ 0 by positivity)
  unfold localProb
  linear_combination hl + hr - he


lemma separation_mix [Fintype I] (hn : 2 ≤ n) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
    (f : Whole n → I) :
    step θ (fun e => separated f (edge e)) ≤ avg (separated f) + 1/n := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := split_separated (halves n) f (by simp [Side]; omega) (by simp [Side]; omega)
  simp only [Side,Whole,Fintype.card_fin,Nat.cast_add] at hh
  have hI : localProb f ≤ 1 := by
    have := inside_nonempty hn
    have hl (g : Side n → I) : avg (separated g) ≤ 1 := by
      rw [← avg_const (A:=Inside n) 1]
      refine avg_le fun u => ?_
      unfold separated
      split <;> norm_num
    unfold localProb
    linarith only [hl (f ∘ left (halves n)),hl (f ∘ right (halves n))]
  have hi : (2*n-1:ℝ)*(localProb f - avg (separated f)) ≤ 1 := by
    unfold localProb at hI ⊢
    linarith only [hh,hI]
  have hn' : 0 < (2*n-1:ℝ) := by linarith
  have hb : (0:ℝ) ≤ n-θ*(2*n-1) := by
    linarith only [mul_le_mul_of_nonneg_right hθ' hn'.le]
  have hc : (n-θ*(2*n-1))*(localProb f - avg (separated f)) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hn'
    linarith only [h, mul_nonneg hθ hn'.le, mul_le_mul_of_nonneg_left hi hb]
  have he : step θ (fun e => separated f (edge e)) =
      (1-θ)*localProb f + θ*crossProb f := by
    change (1-θ)/2 * avg (separated (f ∘ left (halves n))) +
      (1-θ)/2 * avg (separated (f ∘ right (halves n))) + θ*crossProb f = _
    unfold localProb
    ring
  rw [he]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  rw [mul_add (n:ℝ) (avg _),mul_one_div_cancel (by positivity)]
  linear_combination hc - θ * (separation_eq hn f)



variable (q : ℕ) [NeZero q]

def value {V : Type} [Fintype V] (g : Graph V) : ℝ := opt q g

lemma increment {V : Type} [Fintype V] (g : Graph V) (e : Pair V) :
    value q (e ::ₘ g) = value q g + 1 - feasible q (opt q g) (e ::ₘ g) := by
  have h := opt_mono q (Multiset.le_cons_self g e)
  have h' := opt_succ q g e
  unfold value feasible
  split
  · rw [show opt q (e ::ₘ g) = opt q g by omega]
    ring
  · rw [show opt q (e ::ₘ g) = opt q g + 1 by omega]
    simp

lemma value_step (hn : 2 ≤ n) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2) (g : Graph (Whole n)) :
    avg (fun e => value q (e ::ₘ g)) ≤
    step θ (fun a => value q (edge a ::ₘ g)) + 1/n := by
  have := whole_nonempty hn
  obtain ⟨I,_,f,hf⟩ := success_profile q (opt q g) g
  simp only [increment,hf,avg_sub,step_sub,avg_const,step_const hn]
  linarith only [separation_mix hn hθ hθ' f]

lemma value_words (hn : 2 ≤ n) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
    (m : ℕ) (g : Graph (Whole n)) :
    draws (value q) (m+1) g ≤
      step θ (fun a => draws (value q) m (edge a ::ₘ g)) + 1/n := by
  have := whole_nonempty hn
  have h := draws_le (value_step q hn hθ hθ') m g
  rw [← draws_succ,draws_add,draws_const] at h
  simp only [step,draws_add,draws_mul,draws_end] at h ⊢
  exact h

/-- Replacing each occurrence of the mixed model by an ordinary draw
costs at most the reciprocal of the size of one part in expectation. -/
lemma value_compare (hn : 2 ≤ n) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
    (m : ℕ) (w : State n) :
    draws (value q) m (whole w) ≤ mix θ (fun u => value q (whole u)) m w + m/n := by
  induction m generalizing w with
  | zero => simp [draws,mix]
  | succ m ih =>
    have hh := step_le hθ (by linarith) (fun a => ih (put w a))
    simp only [whole_put,step_add,step_const hn] at hh
    rw [mix,Nat.cast_succ,add_div,← add_assoc]
    exact (value_words q hn hθ hθ' m (whole w)).trans (add_le_add_left hh _)


end SparseColours.Occ.Slope
