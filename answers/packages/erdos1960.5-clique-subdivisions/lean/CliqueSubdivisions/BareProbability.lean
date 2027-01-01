module

public import CliqueSubdivisions.BareBox

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Forest Pivot

variable {n : ℕ} {z y x δ η C : ℝ}

variable {w : EdgeSet n → ℝ} {m k : ℕ}

/-- Exact parameter divided by the vertex count. -/
def targetProb (n : ℕ) (z : ℝ) := parameter z/n

lemma target_eq (n : ℕ) (z : ℝ) :
    targetProb n z = z / ((n:ℝ)*(1-Real.exp (-z))) := by
  rw [targetProb,parameter,div_div,mul_comm (1-Real.exp (-z))]

lemma Band.target_mem (h : Band n z) : targetProb n z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (parameter_pos h.pos).le h.count'.le,(div_le_one h.count').mpr
    ((parameter_le h.center).trans (by exact_mod_cast h.two))⟩

lemma Band.prob_order (h : Band n z) :
    probAt n (lowerZ n z) ≤ targetProb n z ∧ targetProb n z ≤ probAt n (upperZ n z) := by
  rw [targetProb,le_div_iff₀ h.count',div_le_iff₀ h.count']
  constructor <;> linarith only [h.prob_left,h.prob_right,h.step_pos]

def center (n : ℕ) (x : ℝ) := ((n.choose 2:ℕ):ℝ) * probAt n x

def margin (n : ℕ) (z : ℝ) := (n:ℝ)*stepSize n z/32

private lemma choose_two (n : ℕ) :
    ((n.choose 2:ℕ):ℝ) = n*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,ih,Nat.cast_succ]
    ring

private lemma center_eq (n : ℕ) (x : ℝ) :
    2*center n x = n*(n*probAt n x) - n*probAt n x := by
  rw [center,choose_two]
  ring

private lemma center_le (hn : 0 < n) (hx : Forest.Small x) : center n x ≤ n := by
  have hp := (Growth.probAt_mem n x).1
  have hn' : (0:ℝ) < n := by positivity
  have he := mul_le_mul_of_nonneg_left (prob_two hn hx) hn'.le
  linarith only [center_eq n x,he,mul_nonneg hn'.le hp]

lemma left_count (h : Band n z) (hm : 2*(m:ℝ) = n*parameter z)
    (hk : |(k:ℝ) - center n (lowerZ n z)| < margin n z) : k ≤ m := by
  have hp := (Growth.probAt_mem n (lowerZ n z)).1
  have he := mul_le_mul_of_nonneg_left h.prob_left h.count'.le
  unfold margin at hk
  apply (Nat.cast_le (α := ℝ)).mp
  linarith only [center_eq n (lowerZ n z),he,mul_nonneg h.count'.le hp,h.step_wide,
    hm,(abs_lt.mp hk).2]

lemma right_count (h : Band n z) (hm : 2*(m:ℝ) = n*parameter z)
    (hk : |(k:ℝ) - center n (upperZ n z)| < margin n z) : m ≤ k := by
  have he := mul_le_mul_of_nonneg_left h.prob_right h.count'.le
  unfold margin at hk
  apply (Nat.cast_le (α := ℝ)).mp
  linarith only [center_eq n (upperZ n z),he,prob_two h.count h.right_small,h.step_wide,
    hm,(abs_lt.mp hk).1]

lemma prob_nonnegative (n : ℕ) (x : ℝ) : ∀ S : EdgeSet n, 0 ≤ independent (probAt n x) S :=
  independent_nonneg (Growth.probAt_mem n x).1 (Growth.probAt_mem n x).2

lemma size_error (h : Band n z) (hx : Forest.Small x) :
    prob (independent (probAt n x)) (fun S : EdgeSet n =>
      margin n z ≤ |(S.card:ℝ)-center n x|) ≤ 1024*z := by
  have hn := h.count
  have hz := h.pos
  have hδ := h.step_pos
  have hp := (Growth.probAt_mem n x).1
  have hm : 0 < margin n z := by unfold margin; positivity
  apply (prob_sq_bound (prob_nonnegative _ _) (fun S => (S.card:ℝ)-center n x) hm).trans
  have he (S : EdgeSet n) : (S.card:ℝ)-center n x = 1*S.card + -center n x := by ring
  simp_rw [he]
  rw [independent_sq,one_mul,one_pow,one_mul]
  change (center n x * (1 - probAt n x) + (center n x + -center n x)^2) /
    (margin n z)^2 ≤ _
  rw [add_neg_cancel,sq,zero_mul,add_zero]
  have hc : 0 ≤ center n x := by unfold center; positivity
  calc
    _ ≤ (n:ℝ)/(margin n z)^2 :=
      div_le_div_of_nonneg_right ((mul_le_of_le_one_right hc (sub_le_self _ hp)).trans
        (center_le hn hx)) (sq_nonneg _)
    _ = 1024*z := by
      rw [margin,div_pow,mul_pow,sq (n:ℝ),mul_assoc _ (n:ℝ),h.step_eq]
      field_simp
      ring

lemma fixed_bound (h : Band n z) (hx : Forest.Small x) (m : ℕ)
    (A B : EdgeSet n → Prop)
    (he : ∀ k : ℕ, |(k:ℝ) - center n x| < margin n z →
      ∀ π : Ordering n, A (reveal π m) → B (reveal π k)) :
    prob (prefixMass n m) A ≤ prob (independent (probAt n x)) B + 1024*z := by
  have hh := mixture_le (prob_nonnegative n x)
    (fun S => margin n z ≤ |(S.card:ℝ)-center n x|)
    (fun _ => prob (prefixMass n m) A)
    (fun S => prob uniformOrder (fun π => B (reveal π S.card)))
    (fun _ => by rw [prefix_prob]; exact prob_one uniform_nonneg (uniform_sum _) _)
    (fun _ => prob_nonneg uniform_nonneg _) (fun S hs => by
      rw [prefix_prob]
      exact prob_mono uniform_nonneg (he _ (lt_of_not_ge hs)))
  rw [← sum_mul,independent_sum,one_mul,← random_prefix] at hh
  exact hh.trans (add_le_add le_rfl (size_error h hx))

structure Law (w : EdgeSet n → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ w S
  total : ∑ S, w S = 1
  card : ∀ S T, S.card = T.card → w S = w T

lemma independent_law (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Law (n := n) (independent p) :=
  ⟨independent_nonneg hp.1 hp.2,independent_sum _ _,fun _ _ he => by simp [independent,he]⟩

lemma AtParameter.law (hw : AtParameter n z w) (h : Band n z) : Law w := by
  rcases hw with hw|⟨m,_,hw⟩
  · rw [hw,← target_eq]
    exact independent_law n h.target_mem
  rw [hw]
  exact ⟨prefix_nonneg n m,prefix_sum n m,prefix_card n m⟩

lemma left_error (h : Band n z) (hw : AtParameter n z w) (C : ℝ) :
    prob w (fun S => ¬ fromLeft z C S) ≤ prob (independent (probAt n (lowerZ n z)))
      (fun S : EdgeSet n => ¬ fits (lowerZ n z) C S) + 1024*z := by
  rcases hw with hw|⟨m,hm,hw⟩
  · rw [hw,← target_eq]
    apply le_add_of_le_of_nonneg _ (by have := h.pos; positivity)
    have he := independent_mono (Growth.probAt_mem n _).1 h.prob_order.1 h.target_mem.2
      _ (fromLeft_mono n z C)
    rw [prob_not (independent_sum _ _),prob_not (independent_sum _ _)]
    apply sub_le_sub_left
    exact (prob_mono (prob_nonnegative n _) (fun S hs => ⟨S,Subset.refl _,hs⟩)).trans he
  rw [hw]
  apply fixed_bound h h.left_small
  intro k hk π hf hs
  exact hf ⟨_,reveal_mono π (left_count h hm hk),hs⟩

lemma right_error (h : Band n z) (hw : AtParameter n z w) (C : ℝ) :
    prob w (fun S => ¬ fromRight z C S) ≤ prob (independent (probAt n (upperZ n z)))
      (fun S : EdgeSet n => ¬ fits (upperZ n z) C S) + 1024*z := by
  rcases hw with hw|⟨m,hm,hw⟩
  · rw [hw,← target_eq]
    apply le_add_of_le_of_nonneg _ (by have := h.pos; positivity)
    have he : Monotone (fun S : EdgeSet n => ¬ fromRight z C S) :=
      fun _ _ hst hn hf => hn (fromRight_anti n z C hst hf)
    apply (independent_mono h.target_mem.1 h.prob_order.2 (Growth.probAt_mem n _).2 _ he).trans
    exact prob_mono (prob_nonnegative n _) fun S hn hs => hn ⟨S,Subset.refl _,hs⟩
  rw [hw]
  apply fixed_bound h h.right_small
  intro k hk π hf hs
  exact hf ⟨_,reveal_mono π (right_count h hm hk),hs⟩

def error (n : ℕ) (x C : ℝ) :=
  prob (independent (probAt n x)) (fun S : EdgeSet n => ¬ fits x C S)

/-- The transfer costs one binomial deviation on each side of the bracket. -/
theorem profile_bound (h : Band n z) (hw : AtParameter n z w) (hc : 0 ≤ C)
    (hs : (32*C+4)/scale n z ≤ 1/8) :
    prob w (fun S => ¬ fits z (32*C+4) S) ≤
      error n (lowerZ n z) C + error n (upperZ n z) C + 2048*z := by
  refine le_trans (prob_add (hw.law h).nonneg (B := fun S => ¬ fromLeft z C S)
    (C := fun S => ¬ fromRight z C S) ?_) ?_
  · intro S hf hl hu
    exact hf (interpolate h hc hs (not_not.mp hl) hu)
  have he := add_le_add (left_error h hw C) (right_error h hw C)
  unfold error
  linarith only [he]

end

end CliqueSubdivisions.Bare
