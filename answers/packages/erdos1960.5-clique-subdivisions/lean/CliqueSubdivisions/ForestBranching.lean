module

public import CliqueSubdivisions.SimplicityCore

/-! Rooted forest coefficients. Exposing a root gives the convolution
for the first generation. Remaining vertices contribute the unrooted weight. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Rooted forests on a set of attached vertices, with a prescribed root set. -/
def attached (a t : ℕ) : ℝ :=
  if t = 0 then 1 else (a:ℝ)*((a:ℝ)+t)^(t-1)

@[simp] lemma attached_zero (a : ℕ) : attached a 0 = 1 := by simp [attached]

lemma attached_nonneg (a t : ℕ) : 0 ≤ attached a t := by
  unfold attached
  split <;> positivity

lemma attached_mul (a t : ℕ) :
    attached a t * ((a:ℝ)+t) = a*((a:ℝ)+t)^t := by
  cases t with
  | zero => simp
  | succ t => simp only [attached,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,pow_succ,mul_assoc]

private lemma binomial (x y : ℝ) (n : ℕ) :
    (∑ j ∈ range (n+1), (n.choose j:ℝ)*x^j*y^(n-j)) = (x+y)^n := by
  rw [add_pow]
  exact sum_congr rfl fun j _ => by ring

private lemma first_moment (x y : ℝ) (n : ℕ) :
    (∑ j ∈ range (n+1+1), ((n+1).choose j:ℝ)*x^j*y^(n+1-j)*j) =
      (n+1:ℝ)*x*(x+y)^n := by
  rw [sum_range_succ',Nat.cast_zero,mul_zero,add_zero,← binomial,mul_sum]
  apply sum_congr rfl
  intro j _
  have h : ((n+1).choose (j+1):ℝ)*(j+1) = (n+1:ℝ)*n.choose j :=
    by exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
  rw [Nat.succ_sub_succ_eq_sub,pow_succ,Nat.cast_add,Nat.cast_one]
  linear_combination x^j*x*y^(n-j)*h

lemma attached_add (a b t : ℕ) :
    (∑ j ∈ range (t+1), (t.choose j:ℝ)*(b:ℝ)^j*attached (a+j) (t-j)) =
      attached (a+b) t := by
  cases t with
  | zero => simp
  | succ t =>
    let y : ℝ := a+(t+1:ℝ)
    have hy : 0 < y := by unfold y; positivity
    apply mul_right_cancel₀ hy.ne'
    rw [sum_mul]
    calc
      _ = ∑ j ∈ range (t+1+1), (((t+1).choose j:ℝ)*(b:ℝ)^j*y^(t+1-j)*a +
          ((t+1).choose j:ℝ)*(b:ℝ)^j*y^(t+1-j)*j) := by
        apply sum_congr rfl
        intro j hj
        have h : ((a+j:ℕ):ℝ) + ((t+1-j:ℕ):ℝ) = y := by
          unfold y
          exact_mod_cast (show a+j+(t+1-j) = a+(t+1) by have := mem_range.mp hj; omega)
        rw [mul_assoc,← h,attached_mul,h]
        push_cast
        ring
      _ = _ := by
        rw [sum_add_distrib,← sum_mul,binomial,first_moment]
        simp only [attached,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,Nat.cast_add,Nat.cast_one]
        rw [show (a:ℝ)+b+(t+1:ℝ) = b+y by unfold y; ring,pow_succ]
        unfold y
        ring

/-- The weight recursion with a marked set of vertices, one support edge per mark. -/
def freeWeight (w : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, a => ∑ j ∈ range (n-(a-1)+1),
      ((n-(a-1)).choose j:ℝ)*w^j*freeWeight w n (a-1+j)

/-- Weights outside the core when s vertices can serve as roots. -/
def rootedWeight (s n : ℕ) (w : ℝ) :=
  ∑ a ∈ range (n+1), (n.choose a:ℝ)*(s*w)^a*freeWeight w n a

lemma free_step (a b : ℕ) (w : ℝ) :
    freeWeight w (a+b+1) (a+1) =
      ∑ j ∈ range (b+1), (b.choose j:ℝ)*w^j*freeWeight w (a+b) (a+j) := by
  simp only [freeWeight,Nat.add_sub_cancel_left,Nat.add_sub_cancel]

lemma free_mark (n : ℕ) (w : ℝ) : freeWeight w n 0 = freeWeight w n 1 := by
  cases n <;> rfl

lemma free_nonneg {w : ℝ} (hw : 0 ≤ w) (n a : ℕ) : 0 ≤ freeWeight w n a := by
  induction n generalizing a with
  | zero => simp [freeWeight]
  | succ n ih =>
    rw [freeWeight]
    exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (ih _)

lemma rooted_nonneg {w : ℝ} (hw : 0 ≤ w) (s n : ℕ) : 0 ≤ rootedWeight s n w :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (free_nonneg hw _ _)

def expansion (a b : ℕ) (w : ℝ) :=
  ∑ t ∈ range (b+1), (b.choose t:ℝ)*attached a t*w^t*freeWeight w (b-t) 0

lemma expansion_add (a s b : ℕ) (w : ℝ) :
    (∑ j ∈ range (b+1), (b.choose j:ℝ)*(s*w)^j*expansion (a+j) (b-j) w) =
      expansion (a+s) b w := by
  let g (j r : ℕ) := (b.choose j:ℝ)*(s*w)^j *
    (((b-j).choose r:ℝ)*attached (a+j) r*w^r*freeWeight w (b-j-r) 0)
  calc
    _ = ∑ j ∈ range (b+1), ∑ r ∈ range (b+1-j), g j r := by
      apply sum_congr rfl
      intro j hj
      rw [show b+1-j = b-j+1 by have := mem_range.mp hj; omega,expansion,mul_sum]
    _ = ∑ t ∈ range (b+1), ∑ j ∈ range (t+1), g j (t-j) :=
      (sum_range_diag_flip _ _).symm
    _ = _ := by
      apply sum_congr rfl
      intro t _
      rw [← attached_add,mul_sum,sum_mul,sum_mul]
      apply sum_congr rfl
      intro j hj
      have h : j ≤ t := Nat.le_of_lt_succ (mem_range.mp hj)
      have hc : (b.choose j:ℝ)*(b-j).choose (t-j) = (b.choose t:ℝ)*t.choose j :=
        by exact_mod_cast (Nat.choose_mul h).symm
      unfold g
      rw [Nat.sub_sub, Nat.add_sub_of_le h,mul_pow]
      rw [show w^t = w^j*w^(t-j) from (pow_add w j _).symm.trans
        (by rw [Nat.add_sub_of_le h]) |>.symm]
      linear_combination (s:ℝ)^j * w^j * w^(t-j) * attached (a+j) (t-j) *
        freeWeight w (b-t) 0 * hc

lemma free_expansion (a b : ℕ) (w : ℝ) :
    freeWeight w (a+b) a = expansion a b w := by
  suffices h : ∀ n a b, a+b = n → freeWeight w n a = expansion a b w from h _ _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro (_ | a) b hn
    · subst n
      rw [zero_add,expansion,sum_eq_single_of_mem 0 (by simp)]
      · simp
      intro t _ ht
      simp [attached,ht]
    subst n
    rw [Nat.add_right_comm,free_step,← expansion_add]
    apply sum_congr rfl
    intro j hj
    rw [Nat.cast_one,one_mul]
    exact congrArg (_ * ·) (ih _ (by omega) _ _ (by have := mem_range.mp hj; omega))

lemma rooted_expansion (s b : ℕ) (w : ℝ) :
    rootedWeight s b w = expansion s b w := by
  have he := expansion_add 0 s b w
  simp only [zero_add] at he
  rw [← he]
  apply sum_congr rfl
  intro j hj
  have h := free_expansion j (b-j) w
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))] at h
  rw [h]

end

end CliqueSubdivisions.Forest
