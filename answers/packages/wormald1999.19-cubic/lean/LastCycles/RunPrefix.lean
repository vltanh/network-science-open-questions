module

public import LastCycles.PatternLimit

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A V : Type} [Fintype A] [Fintype V]
  {d n k M i t : ℕ} {x h S : ℝ}
  {E H : Finset (A × A)} {q : A → ℕ} {f : A ↪ V} {G J : Graph V}
  {a b : A} {u v : V} {e : A × A} {R : Profile A}
variable {m η c C : ℝ}

open Filter Topology

variable {P Q : Graph V → ℝ}

lemma runTo_mono (hG : Valid d univ G) (h : ∀ J, Valid d univ J → P J ≤ Q J)
    (i : ℕ) (S x : ℝ) :
    runTo d P S i G x ≤ runTo d Q S i G x := by
  induction i generalizing G x with
  | zero => exact h _ hG
  | succ i ih =>
    rw [runTo,runTo]
    split
    · exact div_le_div_of_nonneg_right
        (sum_le_sum fun _ hp => ih (hG.link hp) _) (by positivity)
    exact h G hG

lemma runTo_eq (hG : Valid d univ G) (h : ∀ J, Valid d univ J → P J = Q J)
    (i : ℕ) (S x : ℝ) :
    runTo d P S i G x = runTo d Q S i G x :=
  le_antisymm (runTo_mono hG (fun J hh => (h J hh).le) _ _ _)
    (runTo_mono hG (fun J hh => (h J hh).ge) _ _ _)

lemma runTo_const (d i : ℕ) (S x c : ℝ) (G : Graph V) :
    runTo d (fun _ => c) S i G x = c := by
  induction i generalizing G x with
  | zero => rfl
  | succ i ih =>
    rw [runTo]
    split
    · rename_i h
      have hp : 0 < (#(options d univ G):ℝ) := by exact_mod_cast card_pos.mpr h.1
      simp only [ih,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']
    exact rfl

lemma runTo_sum {A : Type} (d i : ℕ) (S x : ℝ) (G : Graph V)
    (T : Finset A) (p : A → Graph V → ℝ) :
    runTo d (fun J => ∑ a ∈ T, p a J) S i G x = ∑ a ∈ T, runTo d (p a) S i G x := by
  induction i generalizing G x with
  | zero => rfl
  | succ i ih =>
    simp only [runTo]
    split
    · simp only [ih]
      rw [sum_comm]
      simp only [div_eq_mul_inv,sum_mul]
    rfl

lemma runTo_sub (d i : ℕ) (S x : ℝ) (G : Graph V) (P Q : Graph V → ℝ) :
    runTo d (fun J => P J-Q J) S i G x = runTo d P S i G x - runTo d Q S i G x := by
  induction i generalizing G x with
  | zero => rfl
  | succ i ih =>
    simp only [runTo]
    split
    · simp only [ih,sum_sub_distrib,sub_div]
    rfl

lemma runTo_abs (d i : ℕ) (S x : ℝ) (G : Graph V) (P : Graph V → ℝ) :
    |runTo d P S i G x| ≤ runTo d (fun J => |P J|) S i G x := by
  induction i generalizing G x with
  | zero => exact le_rfl
  | succ i ih =>
    simp only [runTo]
    split
    · rw [abs_div,Nat.abs_cast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => ih _ _)
    exact le_rfl

def prefixAvg (d n : ℕ) (S : ℝ) (P : Graph (Fin n) → ℝ) :=
  runTo d P S (d*n/2) emptyGraph 0

def placements (E : Finset (A × A)) (G : Graph V) :=
  univ.filter (fun f : A ↪ V => present E f G)

def placed (E : Finset (A × A)) (G : Graph V) : ℝ := #(placements E G)

lemma placed_zero_charge (E : Finset (A × A)) (hG : Valid d univ G) :
    placed E G = ∑ f : A ↪ V, indicator (contains d E (fun _ => 0) f) G := by
  rw [placed,placements]
  have h (f : A ↪ V) (_ : f ∈ univ) :
      indicator (contains d E (fun _ => 0) f) G =
        if present E f G then (1:ℝ) else 0 := by
    simp only [indicator,contains,Nat.add_zero,show (∀ u, deg G (f u) ≤ d) from
      fun _ => hG.bound _,implies_true,and_true]
  rw [sum_congr rfl h,← sum_filter (fun f : A ↪ V => present E f G) (fun _ => (1:ℝ)),
    sum_const,nsmul_eq_mul,mul_one]

lemma prefix_count (E : Finset (A × A)) (d n : ℕ) (S : ℝ) :
    prefixAvg d n S (placed E) =
      ∑ f : A ↪ Fin n, prefixAvg d n S (indicator (contains d E (fun _ => 0) f)) := by
  unfold prefixAvg
  rw [runTo_eq (empty_valid d _) (fun _ hv => placed_zero_charge E hv),
    runTo_sum _ _ _ _ _ _ (fun f => indicator (contains d E (fun _ => 0) f))]

end LastCycles
