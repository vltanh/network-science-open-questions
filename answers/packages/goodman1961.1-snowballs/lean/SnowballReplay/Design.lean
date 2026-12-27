module

public import SnowballReplay.Rows
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset
noncomputable section

namespace SnowballReplay

/-- The mass of the seed set S in V, used only for S contained in V. -/
def mass (p : ℝ) (V S : People) : ℝ :=
  p ^ S.card * (1-p) ^ (V.card - S.card)

/-- Expectation over all seed sets, with no ordering of the selected people. -/
def avg (p : ℝ) (V : People) (f : People → ℝ) : ℝ :=
  ∑ S ∈ V.powerset, mass p V S * f S

def variance (p : ℝ) (V : People) (f : People → ℝ) : ℝ :=
  avg p V fun S => (f S - avg p V f) ^ 2

/-- Expectation of an arbitrary test function on a binomial count. -/
def binomial (a : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), (n.choose i : ℝ) * (a^i * (1-a)^(n-i) * f i)

def hitChance (p : ℝ) (m : ℕ) : ℝ := 1 - (1-p)^m

variable {p a : ℝ} {V S W B C : People} {m n : ℕ}

theorem mass_pos (hp : 0 < p) (hp' : p < 1) (V S : People) :
    0 < mass p V S :=
  mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)

theorem hitChance_pos (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    0 < hitChance p m :=
  sub_pos.mpr (pow_lt_one₀ (sub_pos.mpr hp').le (sub_lt_self _ hp) hm.ne')

theorem hitChance_lt (hp' : p < 1) (m : ℕ) : hitChance p m < 1 :=
  sub_lt_self _ (pow_pos (sub_pos.mpr hp') _)

@[simp] theorem binomial_zero (a : ℝ) (f : ℕ → ℝ) : binomial a 0 f = f 0 := by
  simp [binomial]

theorem binomial_succ (a : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    binomial a (n+1) f =
      (1-a) * binomial a n f + a * binomial a n (fun i => f (i+1)) := by
  unfold binomial
  rw [sum_choose_succ_mul (fun i j => a^i * (1-a)^j * f i) n, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [show n+1-i=n-i+1 by omega, pow_succ]
    ring
  · refine sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ring

@[simp] theorem binomial_const (a : ℝ) (n : ℕ) (v : ℝ) :
    binomial a n (fun _ => v) = v := by
  induction n with
  | zero => simp
  | succ n ih => rw [binomial_succ, ih]; ring

theorem binomial_congr {f g : ℕ → ℝ} (he : ∀ i ≤ n, f i = g i) :
    binomial a n f = binomial a n g := by
  refine sum_congr rfl fun i hi => ?_
  rw [he i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem binomial_affine (a : ℝ) (n : ℕ) (c d : ℝ) :
    binomial a n (fun i => c + d * i) = c + d * (a * n) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [binomial_succ, ih, show (fun i : ℕ => c + d * ↑(i+1)) =
      (fun i : ℕ => c+d+d*i) by funext i; rw [Nat.cast_add, Nat.cast_one]; ring, ih]
    rw [Nat.cast_add, Nat.cast_one]
    ring

theorem binomial_square (a : ℝ) (n : ℕ) (c d : ℝ) :
    binomial a n (fun i => (c + d * i)^2) =
      (c + d * (a * n))^2 + d^2 * (a * (1-a) * n) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [binomial_succ, ih, show (fun i : ℕ => (c + d * ↑(i+1))^2) =
      (fun i : ℕ => (c+d+d*i)^2) by funext i; rw [Nat.cast_add, Nat.cast_one]; ring, ih]
    rw [Nat.cast_add, Nat.cast_one]
    ring

theorem binomial_geometric (a t : ℝ) (n : ℕ) :
    binomial a n (fun i => t^i) = (1-a+a*t)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : binomial a n (fun i => t^(i+1)) = t * binomial a n (fun i => t^i) := by
      unfold binomial
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      dsimp only
      rw [pow_succ]
      ring
    rw [binomial_succ, he, ih, pow_succ]
    ring

theorem avg_card (p : ℝ) (V : People) (f : ℕ → ℝ) :
    avg p V (fun S => f S.card) = binomial p V.card f := by
  simpa only [avg,mass,binomial,nsmul_eq_mul] using
    (sum_powerset_apply_card (x:=V) (fun i => p^i * (1-p)^(V.card-i) * f i))

@[simp] theorem avg_const (p : ℝ) (V : People) (v : ℝ) : avg p V (fun _ => v) = v :=
  (avg_card p V (fun _ => v)).trans (binomial_const _ _ _)

theorem avg_congr {f g : People → ℝ} (he : ∀ S ⊆ V, f S = g S) :
    avg p V f = avg p V g := by
  refine sum_congr rfl fun S hS => ?_
  rw [he S (mem_powerset.mp hS)]

theorem avg_affine (p : ℝ) (V : People) (f : People → ℝ) (c d : ℝ) :
    avg p V (fun S => c + d * f S) = c + d * avg p V f := by
  calc
    _ = avg p V (fun _ => c) + d * avg p V f := by
      unfold avg
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun S _ => by ring
    _ = _ := by rw [avg_const]

theorem avg_two_values (p : ℝ) (V : People) (c d : ℝ) :
    avg p V (fun S => if S = ∅ then c else d) =
    (1-hitChance p V.card)*c + hitChance p V.card*d := by
  calc
    _ = avg p V (fun S => if S = ∅ then c-d else 0) + avg p V (fun _ => d) := by
      unfold avg
      rw [← sum_add_distrib]
      refine sum_congr rfl fun S hS => ?_
      dsimp only
      split <;> ring
    _ = _ := by
      rw [avg_const]
      simp only [avg, mul_ite, mul_zero, sum_ite_eq', empty_mem_powerset,
        ite_true, hitChance, mass, card_empty, pow_zero, Nat.sub_zero]
      ring

theorem mass_union (h : Disjoint V W) (hS : S ⊆ V) (hB : B ⊆ W) :
    mass p (V ∪ W) (S ∪ B) = mass p V S * mass p W B := by
  have h' : Disjoint S B := h.mono hS hB
  have h₁ := card_le_card hS
  have h₂ := card_le_card hB
  unfold mass
  rw [card_union_of_disjoint h, card_union_of_disjoint h',
    show V.card + W.card - (S.card + B.card) =
      V.card-S.card + (W.card-B.card) by omega, pow_add, pow_add]
  ring

private theorem inter_union_left (h : Disjoint V W) (hS : S ⊆ V) (hB : B ⊆ W) :
    (S ∪ B) ∩ V = S := by
  ext x
  rw [mem_inter, mem_union]
  exact ⟨fun ⟨h₁,h₂⟩ => h₁.resolve_right fun hx => disjoint_left.mp h h₂ (hB hx),
    fun hx => ⟨Or.inl hx, hS hx⟩⟩

/-- Independent restrictions of a Bernoulli seed set to disjoint subpopulations. -/
theorem avg_union (h : Disjoint V W) (p : ℝ) (f : People → ℝ) :
    avg p (V ∪ W) f = avg p V (fun S => avg p W fun B => f (S ∪ B)) := by
  symm
  unfold avg
  simp only [mul_sum]
  rw [← sum_product']
  refine sum_bij (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hs,hb⟩ := mem_product.mp hx
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hs) (mem_powerset.mp hb))
  · rintro ⟨S,B⟩ h₁ ⟨S',B'⟩ h₂ he
    simp only [mem_product, mem_powerset] at h₁ h₂
    change S ∪ B = S' ∪ B' at he
    apply Prod.ext
    · exact (inter_union_left h h₁.1 h₁.2).symm.trans
        ((congrArg (· ∩ V) he).trans (inter_union_left h h₂.1 h₂.2))
    · rw [union_comm S B, union_comm S' B'] at he
      exact (inter_union_left h.symm h₁.2 h₁.1).symm.trans
        ((congrArg (· ∩ W) he).trans (inter_union_left h.symm h₂.2 h₂.1))
  · intro S hS
    refine ⟨(S ∩ V,S ∩ W),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp hS)]
  · intro x hx
    obtain ⟨hs,hb⟩ := mem_product.mp hx
    rw [mass_union h (mem_powerset.mp hs) (mem_powerset.mp hb), mul_assoc]

end SnowballReplay
