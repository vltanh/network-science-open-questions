module

public import SparseColours.ReverseWeight

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {E : Type} (b : E → Bool) {j L : ℕ} {f g : Multiset E → ℝ}

def removed (x : Multiset E) : Multiset E := x.filter (fun e => b e = true)

def rest (x : Multiset E) : Multiset E := x.filter (fun e => b e ≠ true)

def degree (x : Multiset E) := (removed b x).card

def slice (j : ℕ) (f : Multiset E → ℝ) (x : Multiset E) :=
  if degree b x = j then f x else 0

def flag (a : E) : ℝ := if b a then 1 else 0

lemma flag_nn (a : E) : 0 ≤ flag b a := by unfold flag; split <;> norm_num

lemma degree_le (x : Multiset E) : degree b x ≤ x.card :=
  Multiset.card_le_card (Multiset.filter_le _ _)

lemma decomp (x : Multiset E) : removed b x + rest b x = x :=
  Multiset.filter_add_not _ _

lemma rest_le (x : Multiset E) : rest b x ≤ x := Multiset.filter_le _ _

lemma incident_step {e : E} (he : b e = true) (x : Multiset E) :
    degree b (e ::ₘ x) = degree b x + 1 ∧ rest b (e ::ₘ x) = rest b x ∧
    removed b (e ::ₘ x) = e ::ₘ removed b x := by
  simp [degree,rest,removed,he]

lemma absent_step {e : E} (he : b e ≠ true) (x : Multiset E) :
    degree b (e ::ₘ x) = degree b x ∧ rest b (e ::ₘ x) = e ::ₘ rest b x ∧
    removed b (e ::ₘ x) = removed b x := by
  simp [degree,rest,removed,he]

lemma degree_mark (x : Multiset E) :
    mark (fun _ e => flag b e) x = (degree b x : ℝ) := by
  induction x using Multiset.induction_on with
  | empty => simp [degree,removed]
  | cons a x ih =>
    rw [mark_cons,ih]
    by_cases ha : b a = true
    · rw [(incident_step b ha x).1]
      simp [flag,ha,add_comm]
    · rw [(absent_step b ha x).1]
      simp [flag,ha]

lemma slice_nn (j : ℕ) (hf : ∀ x, 0 ≤ f x) (x : Multiset E) : 0 ≤ slice b j f x := by
  unfold slice
  split
  · exact hf _
  · exact le_rfl

lemma slice_step (j : ℕ) (f : Multiset E → ℝ) (x : Multiset E) :
    mark (fun y e => flag b e * slice b j (fun z => f (e ::ₘ z)) y) x =
      (j+1:ℝ) * slice b (j+1) f x := by
  have eq : mark (fun y e => flag b e * slice b j (fun z => f (e ::ₘ z)) y) x =
      mark (fun _ e => slice b (j+1) f x * flag b e) x := by
    refine mark_congr _ ?_
    rintro y e rfl
    by_cases he : b e = true
    · simp [slice,flag,he,(incident_step b he y).1]
    · simp [flag,he]
  rw [eq,mark_mul,degree_mark]
  unfold slice
  split
  · rename_i h
    rw [h,Nat.cast_succ,mul_comm]
  · simp

variable [Fintype E]

def rate := avg (flag b)

lemma rate_nn : 0 ≤ rate b := avg_nonneg (flag_nn b)

lemma slices (L : ℕ) (f : Multiset E → ℝ) :
    mass L f = ∑ j ∈ range L, mass L (slice b j f) := by
  rw [← mass_sum L (range L) (fun x j => slice b j f x)]
  apply mass_congr
  intro x hx
  have hj : degree b x < L := (degree_le b x).trans_lt hx
  simp [slice,hj]

lemma slice_mark (L j : ℕ) (hf : ∀ x, 0 ≤ f x) :
    (j+1:ℝ) * mass L (slice b (j+1) f) ≤
      L * mass (L-1) (slice b j (fun y => avg fun e => flag b e * f (e ::ₘ y))) := by
  rw [← mass_mul]
  have he : (fun x => (j+1:ℝ) * slice b (j+1) f x) =
      mark (fun y e => flag b e * slice b j (fun z => f (e ::ₘ z)) y) :=
    funext fun x => (slice_step b j f x).symm
  rw [he]
  refine (mass_mark L (fun y e => mul_nonneg (flag_nn b e)
    (slice_nn b j (fun z => hf (e ::ₘ z)) y))).trans_eq ?_
  refine congrArg (fun g => (L:ℝ) * mass (L-1) g) ?_
  funext y
  by_cases h : degree b y = j <;> simp [slice,h]

lemma slice_mark' (L j : ℕ) (hf : ∀ x, 0 ≤ f x) :
    (j+1:ℝ) * mass L (slice b (j+1) f) ≤
      L * mass L (slice b j (fun y => avg fun e => flag b e * f (e ::ₘ y))) := by
  refine (slice_mark b L j hf).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  apply mass_mono _ (Nat.sub_le L 1)
  exact slice_nn b j fun y => avg_nonneg fun e => mul_nonneg (flag_nn b _) (hf _)

/-- Exponential series coefficient. -/
def term (K : ℝ) (j : ℕ) := K^j / (j.factorial : ℝ)

lemma term_nn {K : ℝ} (h : 0 ≤ K) (j : ℕ) : 0 ≤ term K j := by
  unfold term
  positivity

@[simp] lemma term_zero (K : ℝ) : term K 0 = 1 := by simp [term]

lemma term_step (K : ℝ) (j : ℕ) :
    (j+1:ℝ) * term K (j+1) = K * term K j := by
  rw [term,term,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

lemma term_mono {C K : ℝ} (hc : 0 ≤ C) (h : C ≤ K) (j : ℕ) : term C j ≤ term K j :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hc h _) (by positivity)

lemma series {K : ℝ} (hk : 0 ≤ K) (m : ℕ) :
    ∑ i ∈ range m, term K i ≤ Real.exp K := Real.sum_le_exp_of_nonneg hk _

lemma times_term (K z : ℝ) (j : ℕ) : z^j * term K j = term (z*K) j := by
  simp only [term,mul_pow,mul_div_assoc]

lemma slice_mul (L j : ℕ) (c : ℝ) (f : Multiset E → ℝ) :
    mass L (slice b j (fun y => c * f y)) = c * mass L (slice b j f) := by
  rw [← mass_mul]
  apply mass_congr
  intro x _
  unfold slice
  split <;> simp

lemma slice_le (L j : ℕ) (h : ∀ x, degree b x = j → f x ≤ g x) :
    mass L (slice b j f) ≤ mass L (slice b j g) := by
  apply mass_le
  intro x
  unfold slice
  split
  · exact h x (by assumption)
  · exact le_rfl

omit [Fintype E] in
lemma rest_zero {x : Multiset E} (h : degree b x = 0) : rest b x = x := by
  have hl := decomp b x
  rwa [Multiset.card_eq_zero.mp h, zero_add] at hl

lemma slices_rest (L j : ℕ) (hf : ∀ x, 0 ≤ f x) :
    mass L (slice b j (fun y => f (rest b y))) ≤ term (L * rate b) j * mass L f := by
  induction j with
  | zero =>
    rw [term_zero,one_mul]
    apply mass_le
    intro x
    unfold slice
    split
    · exact le_of_eq (congrArg f (rest_zero b (by assumption)))
    · exact hf x
  | succ j ih =>
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (j+1:ℝ))
    refine (slice_mark' b L j (fun x => hf (rest b x))).trans ?_
    have h (x : Multiset E) :
        avg (fun e => flag b e * f (rest b (e ::ₘ x))) = rate b * f (rest b x) := by
      rw [rate,← avg_mul]
      refine congrArg avg (funext fun e => ?_)
      by_cases he : b e = true
      · rw [(incident_step b he _).2.1]
      · simp [flag,he]
    simp only [h,slice_mul]
    rw [← mul_assoc,← mul_assoc,term_step,mul_assoc ((L:ℝ) * rate b)]
    exact mul_le_mul_of_nonneg_left ih (mul_nonneg (by positivity) (rate_nn b))

lemma rest_mgf (L : ℕ) {z : ℝ} (hz : 0 ≤ z) (hf : ∀ x, 0 ≤ f x) :
    mass L (fun x => z^(degree b x) * f (rest b x)) ≤ Real.exp (z*(L * rate b)) * mass L f := by
  rw [slices b]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (series (mul_nonneg hz (mul_nonneg (Nat.cast_nonneg L) (rate_nn b))) L) (mass_nonneg L hf))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  refine le_trans (slice_le b _ _ (g := fun x => z^i * f (rest b x)) fun x hx => by rw [hx]) ?_
  rw [slice_mul,← times_term,mul_assoc]
  exact mul_le_mul_of_nonneg_left (slices_rest b L i hf) (pow_nonneg hz _)

end SparseColours.Occ
