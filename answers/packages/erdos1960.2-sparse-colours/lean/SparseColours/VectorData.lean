module

public import SparseColours.VectorDefs
public import SparseColours.Centre
public import Mathlib.Data.Fin.Tuple.Take

/-! Crossing times, uniform prefixes and simultaneous localization by the extreme coordinates. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours
open Occ

variable {n P Q R m L t : ℕ} [NeZero P]

/-- Counting successful prefixes includes the initial empty graph. -/
theorem feasible_total_eq_count {V : Type} [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (ω : Fin m → Pair V) :
    total (feasible q r) 0 ω =
      ((univ.filter fun i => opt q (history 0 ω i) ≤ r).card : ℝ) := by
  simp only [total, feasible, sum_boole]

/-- The natural crossing time and the real occupancy sum agree exactly. -/
theorem cast_hitTimes (ω : Fresh (Fin n) (n.choose 2)) (i : HitIndex P Q R n) :
    (hitTimes P Q R n ω i : ℝ) = total (feasible (P+i.1.val) i.2.val) 0 ω.val := by
  rw [hitTimes, feasible_total_eq_count, Nat.floor_natCast]

namespace VectorLaw

abbrev Full (n : ℕ) := Fresh (Fin n) (n.choose 2)

/-- Failure in the prefix is equivalent to having reached the first failure index. -/
theorem crosses {V : Type} [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (ω : Fresh V L) (hm : m ≤ L) :
    r < opt q (prefixBag ω m) ↔ total (feasible q r) 0 ω.val ≤ (m : ℝ) := by
  have hp : prefixBag ω m = lastGraph 0 (first hm ω.val) := by
    rw [prefixBag, last_list, add_zero, ← Fin.ofFn_take_eq_take_ofFn hm]
    rfl
  rw [hp]
  have he := failure_flag q r hm ω.val
  unfold feasible at he
  split_ifs at he with ht hx hy <;> norm_num at he
  · exact iff_of_true (lt_of_not_ge hx) ht
  · exact iff_of_false (not_lt.mpr hy) ht

/-- Monotonicity of the optimum under an enlargement of the palette. -/
theorem more_colours {V : Type} [Fintype V] {p q : ℕ} [NeZero p] [NeZero q]
    (h : p ≤ q) (x : Graph V) : opt q x ≤ opt p x := by
  obtain ⟨c,hc⟩ := exists_opt p x
  refine (opt_le q x (fun v => Fin.castLE h (c v))).trans_eq ?_
  simp only [cost, Fin.castLE_inj] at hc ⊢
  exact hc

/-- Failure indicators for all the palette and budget pairs. -/
def failures (P Q R n : ℕ) [NeZero P] (x : Graph (Fin n)) : HitIndex P Q R n → Prop :=
  fun i => i.2.val < opt (P+i.1.val) x

theorem invariant (hp : 3 ≤ P) : ignoresLeaves (failures P Q R n) := by
  intro x e he
  have hd : degree (incident e.val.1) x = 0 :=
    Multiset.card_eq_zero.mpr (Multiset.filter_eq_nil.mpr he)
  funext i
  simp only [failures, leaf_opt (show 3 ≤ P+i.1.val by omega) x e hd]

theorem prefix_initial {V : Type} [Fintype V] {K : ℕ} (h : L ≤ K)
    (ω : Fresh V K) (hm : m ≤ L) :
    prefixBag (initial h ω) m = prefixBag ω m := by
  simp only [prefixBag, initial]
  change (↑((List.ofFn (Fin.take L h ω.val)).take m) : Graph V) = _
  rw [Fin.ofFn_take_eq_take_ofFn, List.take_take, min_eq_left hm]

/-- Every coordinate crosses in the observed interval, with strictness at the left endpoint. -/
def interior {I : Type} (t L : ℕ) (p : ℕ → I → Prop) : Prop :=
  ∀ i, ¬ p t i ∧ p L i

def observed (P Q R t L : ℕ) [NeZero P] (ω : Full n) :=
  onBand t L (failures P Q R n) (prefixBag ω)

theorem observed_iff (ω : Full n) (i : HitIndex P Q R n)
    (hL : L ≤ n.choose 2) (ht : t ≤ m) (hm : m ≤ L) :
    observed P Q R t L ω m i ↔ hitTimes P Q R n ω i ≤ m := by
  rw [observed, onBand, ite_eq_left ⟨ht,hm⟩, failures, crosses _ _ ω (hm.trans hL),
    ← cast_hitTimes ω i, Nat.cast_le]

theorem interior_of_extremes [NeZero Q] (ht : t ≤ L) (hL : L ≤ n.choose 2)
    (ω : Full n) (he : ¬ total (feasible P 0) 0 ω.val ≤ t)
    (hl : total (feasible Q (R*n)) 0 ω.val ≤ L) :
    interior t L (observed P Q R t L ω) := by
  intro i
  have hq : P+i.1.val ≤ Q := by have := i.1.isLt; omega
  have hr : i.2.val ≤ R*n := by have := i.2.isLt; omega
  simp only [observed, onBand, ite_eq_left (And.intro le_rfl ht),
    ite_eq_left (And.intro ht le_rfl), failures]
  constructor
  · intro h
    have ho := more_colours (show P ≤ P+i.1.val by omega) (prefixBag ω t)
    exact he ((crosses P 0 ω (ht.trans hL)).mp (by omega))
  · have ho := more_colours hq (prefixBag ω L)
    have := (crosses Q (R*n) ω hL).mpr hl
    omega

def miss {I : Type} (t L : ℕ) (p : ℕ → I → Prop) : ℝ :=
  if interior t L p then 0 else 1

theorem fresh_exists {V : Type} [Fintype V] (h : L ≤ lengthAll V) :
    Nonempty (Fresh V L) :=
  Fintype.card_pos_iff.mp (fresh_pos h)

theorem miss_avg [NeZero Q] (ht : t ≤ L) (hL : L ≤ n.choose 2) :
    avg (fun ω : Full n => miss t L (observed P Q R t L ω)) ≤
      failureProb (Fin n) P 0 t + (1 - failureProb (Fin n) Q (R*n) L) := by
  have : Nonempty (Full n) := fresh_exists (by simp [lengthAll])
  let early (ω : Full n) : ℝ := if total (feasible P 0) 0 ω.val ≤ t then 1 else 0
  let late (ω : Full n) : ℝ := if total (feasible Q (R*n)) 0 ω.val ≤ L then 1 else 0
  have he : failureProb (Fin n) P 0 t = avg early := by
    rw [failureProb, Fintype.card_fin]
    congr 1
    exact Subsingleton.elim _ _
  have hl : failureProb (Fin n) Q (R*n) L = avg late := by
    rw [failureProb, Fintype.card_fin]
    congr 1
    exact Subsingleton.elim _ _
  rw [he, hl, ← avg_const (A:=Full n) (1 : ℝ), ← avg_sub, ← avg_add]
  apply avg_le
  intro ω
  unfold early late
  split_ifs with h₁ h₂ h₃
  · unfold miss; split <;> norm_num
  · unfold miss; split <;> norm_num
  · rw [miss, ite_eq_left (interior_of_extremes ht hL ω h₁ h₃)]
    norm_num
  · unfold miss; split <;> norm_num

end VectorLaw
end SparseColours
