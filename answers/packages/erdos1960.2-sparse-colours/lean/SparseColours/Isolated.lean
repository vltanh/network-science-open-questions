module

public import SparseColours.Capping
public import SparseColours.Quantiles

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {m : ℕ} {x : Graph V}

def untouched (x : Graph V) (u : V) : ℝ :=
  if degree (incident u) x = 0 then 1 else 0

def emptyShare (x : Graph V) := avg (untouched x)

def leaf (x : Graph V) (e : Pair V) := untouched x e.val.1

def decay (V : Type) [Fintype V] : ℝ := 1 - 2 / Fintype.card V

lemma cast_pos (hn : 2 ≤ Fintype.card V) : 0 < (Fintype.card V:ℝ) :=
  Nat.cast_pos.mpr (by omega)

lemma decay_nn (hn : 2 ≤ Fintype.card V) : 0 ≤ decay V :=
  sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity))

lemma decay_le (V : Type) [Fintype V] : decay V ≤ 1 := sub_le_self _ (by positivity)

lemma untouched_nn (x : Graph V) (u : V) : 0 ≤ untouched x u := by
  unfold untouched
  split <;> norm_num

lemma untouched_le (x : Graph V) (u : V) : untouched x u ≤ 1 := by
  unfold untouched
  split <;> norm_num

lemma untouched_square (x : Graph V) (u : V) : untouched x u ^ 2 = untouched x u := by
  unfold untouched
  split <;> norm_num

lemma untouched_step (x : Graph V) (a : Pair V) (u : V) :
    untouched (a ::ₘ x) u = untouched x u - flag (incident u) a * untouched x u := by
  by_cases h : incident u a = true
  · simp [untouched,(incident_step _ h _).1,flag,h]
  · simp [untouched,(absent_step _ h _).1,flag,h]

lemma drop_share (x : Graph V) (a : Pair V) :
    0 ≤ emptyShare x - emptyShare (a ::ₘ x) ∧
      emptyShare x - emptyShare (a ::ₘ x) ≤ 2 / Fintype.card V := by
  have he : emptyShare x - emptyShare (a ::ₘ x) =
      avg (fun u => flag (incident u) a * untouched x u) := by
    unfold emptyShare
    rw [← avg_sub]
    simp only [untouched_step,sub_sub_cancel]
  rw [he,← incident_prob a]
  exact ⟨avg_nonneg fun u => mul_nonneg (flag_nn _ _) (untouched_nn _ _),
    avg_le fun u => mul_le_of_le_one_right (flag_nn _ _) (untouched_le _ _)⟩

lemma mean_left (hn : 2 ≤ Fintype.card V) (f : V → ℝ) :
    avg (fun e : Pair V => f e.val.1) = avg f := by
  have hp := cast_pos hn
  have hd : 0 < (Fintype.card V:ℝ) - 1 := by
    have h : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  have hh (a : V) : (∑ b : V, if a ≠ b then f a else 0) =
      ((Fintype.card V:ℝ)-1) * f a := by
    have ho : (univ.filter (fun b => a ≠ b)) = univ.erase a := by ext b; simp [ne_comm]
    rw [← sum_filter,ho,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
      Nat.cast_sub (by omega),Nat.cast_one]
  rw [avg,avg,pair_total (fun a _ => f a),pair_normalise]
  simp only [hh,← mul_sum]
  field_simp

lemma mean_leaf (hn : 2 ≤ Fintype.card V) (x : Graph V) : avg (leaf x) = emptyShare x :=
  mean_left hn _

lemma mean_empty (hn : 2 ≤ Fintype.card V) (x : Graph V) :
    avg (fun a => emptyShare (a ::ₘ x)) = decay V * emptyShare x := by
  have := pair_nonempty hn
  unfold emptyShare
  rw [avg_comm (fun (a : Pair V) u => untouched (a ::ₘ x) u),← mul_avg]
  congr 1
  funext u
  simp only [untouched_step,avg_sub,avg_const,avg_mul]
  change untouched x u - rate (incident u) * untouched x u = _
  rw [incident_rate hn,decay,sub_mul,one_mul]

lemma share_first (hn : 2 ≤ Fintype.card V) (m : ℕ) :
    draws emptyShare m (0 : Graph V) = decay V ^ m := by
  have := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  induction m with
  | zero =>
    change avg (untouched (0 : Graph V)) = _
    have he : untouched (0 : Graph V) = fun _ => 1 := by ext; simp [untouched,degree,removed]
    rw [he,avg_const,pow_zero]
  | succ m ih =>
    rw [draws_succ]
    simp only [mean_empty hn,draws_mul,ih,pow_succ']


lemma mean_square (hn : 2 ≤ Fintype.card V) (x : Graph V) :
    avg (fun a => emptyShare (a ::ₘ x)^2) ≤
      decay V ^ 2 * emptyShare x ^ 2 + (2 / Fintype.card V : ℝ)^2 := by
  have := pair_nonempty hn
  have h (a : Pair V) : (emptyShare x - emptyShare (a ::ₘ x))^2 ≤
      (2 / Fintype.card V : ℝ)^2 :=
    pow_le_pow_left₀ (drop_share x a).1 (drop_share x a).2 2
  have hh := avg_le h
  rw [centered,variance,mean_empty hn,avg_const] at hh
  linarith only [hh,sq_nonneg (emptyShare x - decay V * emptyShare x)]

lemma share_second (hn : 2 ≤ Fintype.card V) (m : ℕ) :
    draws (fun x => emptyShare x ^ 2) m (0 : Graph V) ≤
      (decay V ^ m)^2 + 2 / Fintype.card V := by
  have := pair_nonempty hn
  have hc : decay V ^ 2 ≤ decay V := by
    rw [sq]; exact mul_le_of_le_one_right (decay_nn hn) (decay_le V)
  have hc' := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2 / Fintype.card V:ℝ))
  induction m with
  | zero =>
    have hh := share_first hn 0
    rw [draws] at hh ⊢
    rw [hh]
    exact le_add_of_nonneg_right (by positivity)
  | succ m ih =>
    rw [draws_succ]
    refine (draws_le (mean_square hn) _ _).trans ?_
    rw [draws_add,draws_mul,draws_const,pow_succ' _ m]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) le_rfl).trans ?_
    have hd : decay V * (2 / Fintype.card V : ℝ) =
        (2 / Fintype.card V : ℝ) - (2 / Fintype.card V : ℝ)^2 := by unfold decay; ring
    linarith only [hc',hd]

def leaves (x : Graph V) := mark leaf x

lemma leaves_first (hn : 2 ≤ Fintype.card V) (m : ℕ) :
    draws leaves (m+1) (0 : Graph V) = (m+1:ℝ) * decay V ^ m := by
  unfold leaves
  rw [draws_mark]
  simp only [mean_leaf hn,share_first hn]

lemma leaf_anti (x : Graph V) (e a : Pair V) : leaf (e ::ₘ x) a ≤ leaf x a := by
  rw [leaf,untouched_step,leaf]
  exact sub_le_self _ (mul_nonneg (flag_nn _ _) (untouched_nn _ _))

lemma leaves_expand (x : Graph V) :
    leaves x ^ 2 = mark (fun y e => leaf y e * leaves (e ::ₘ y)) x := by
  rw [sq]
  calc
    _ = mark (fun y e => leaves x * leaf y e) x := (mark_mul _ _ _).symm
    _ = _ := mark_congr _ fun y e h => by rw [h,mul_comm]

lemma leaf_bound (x : Graph V) (e : Pair V) :
    leaf x e * leaves (e ::ₘ x) ≤ leaf x e + leaf x e * leaves x := by
  have hp : 0 ≤ leaf x e := untouched_nn _ _
  have h : leaves (e ::ₘ x) ≤ 1 + leaves x := by
    unfold leaves
    rw [mark_cons]
    exact add_le_add (untouched_le _ _) (mark_le _ fun y a _ => leaf_anti y e a)
  exact (mul_le_mul_of_nonneg_left h hp).trans_eq (by ring)

lemma prior_bound (hn : 2 ≤ Fintype.card V) (m : ℕ) :
    draws (fun x => emptyShare x * leaves x) (m+1) (0 : Graph V) ≤
      (m+1:ℝ) * ((decay V ^ m)^2 + 2 / Fintype.card V) := by
  have hh (x : Graph V) :
      emptyShare x * leaves x ≤ mark (fun y e => emptyShare y * leaf y e) x := by
    rw [leaves,← mark_mul]
    refine mark_le _ ?_
    rintro y e rfl
    exact mul_le_mul_of_nonneg_right (sub_nonneg.mp (drop_share y e).1) (untouched_nn _ _)
  refine (draws_le hh _ _).trans ?_
  rw [draws_mark]
  simp only [mul_avg,mean_leaf hn,← sq]
  exact mul_le_mul_of_nonneg_left (share_second hn m) (by positivity)


lemma decay_powers (hn : 2 ≤ Fintype.card V) (m : ℕ) :
    (decay V ^ m)^2 ≤ (decay V ^ (m+1))^2 + 4 / (Fintype.card V:ℝ) := by
  have h : (decay V ^ m)^2 ≤ 1 := pow_le_one₀ (pow_nonneg (decay_nn hn) _)
    (pow_le_one₀ (decay_nn hn) (decay_le V))
  have hh : 0 ≤ 1 - decay V ^ 2 := sub_nonneg.mpr (pow_le_one₀ (decay_nn hn) (decay_le V))
  have he : 1 - decay V ^ 2 ≤ 4 / (Fintype.card V:ℝ) := by
    unfold decay
    simp only [div_eq_mul_inv]
    linarith only [sq_nonneg (2 * (Fintype.card V:ℝ)⁻¹)]
  rw [pow_succ (decay V) m,mul_pow]
  linarith only [mul_le_of_le_one_right hh h,he]

lemma prior_all (hn : 2 ≤ Fintype.card V) (m : ℕ) :
    draws (fun x => emptyShare x * leaves x) m (0 : Graph V) ≤
      (m:ℝ) * ((decay V ^ m)^2 + 6 / Fintype.card V) := by
  cases m with
  | zero => simp [draws,leaves]
  | succ m =>
    rw [Nat.cast_succ]
    exact (prior_bound hn m).trans (mul_le_mul_of_nonneg_left
      (by
        have he := decay_powers hn m
        simp only [div_eq_mul_inv] at he ⊢
        linarith only [he]) (by positivity))

lemma decay_error (hn : 2 ≤ Fintype.card V) (m : ℕ) :
    decay V ^ m ≤ (decay V ^ m)^2 + 2 * m / (Fintype.card V:ℝ) := by
  have h : 1 - decay V ^ m ≤ 2 * m / (Fintype.card V:ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hi := mul_le_of_le_one_right (by positivity : 0 ≤ 2 / (Fintype.card V:ℝ))
        (pow_le_one₀ (decay_nn hn) (decay_le V) (n:=m))
      rw [pow_succ,Nat.cast_succ]
      have he : decay V ^ m * decay V = decay V ^ m - (2 / Fintype.card V) * decay V ^ m :=
        by nth_rw 2 [decay]; ring
      rw [he]
      simp only [div_eq_mul_inv] at hi ih ⊢
      linarith only [hi,ih]
  linarith only [h,sq_nonneg (1 - decay V ^ m)]

lemma leaves_second (hn : 2 ≤ Fintype.card V) (m : ℕ) :
    draws (fun x => leaves x ^ 2) (m+1) (0 : Graph V) ≤
      (m+1:ℝ)^2 * ((decay V ^ m)^2 + 8 / Fintype.card V) := by
  have he : (fun x : Graph V => leaves x ^ 2) =
      mark (fun y e => leaf y e * leaves (e ::ₘ y)) := funext leaves_expand
  rw [he,draws_mark]
  have h (x : Graph V) : avg (fun e => leaf x e * leaves (e ::ₘ x)) ≤
      emptyShare x + emptyShare x * leaves x := by
    refine (avg_le (leaf_bound x)).trans_eq ?_
    rw [avg_add,avg_mul,mean_leaf hn]
  refine (mul_le_mul_of_nonneg_left (draws_le h m 0) (by positivity :
    (0:ℝ) ≤ m+1)).trans ?_
  rw [draws_add,share_first hn,sq ((m:ℝ)+1),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₀ : 0 ≤ 8 / (Fintype.card V:ℝ) := by positivity
  have h₁ := decay_error hn m
  have h₂ := prior_all hn m
  simp only [div_eq_mul_inv] at h₀ h₁ h₂ ⊢
  linarith only [h₁,h₂,h₀]

end SparseColours.Occ
