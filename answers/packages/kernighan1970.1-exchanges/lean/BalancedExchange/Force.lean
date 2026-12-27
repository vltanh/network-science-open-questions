module

public import BalancedExchange.LayerScore

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B E : Type} [DecidableEq V] [DecidableEq B] [DecidableEq E]
  [Fintype V] [Fintype B] [Fintype E] {x y : V ⊕ E → B} {L : Finset (Finset V)} {n : ℕ}
  {P b : (V ⊕ E → B) → ℝ}

/-- A constraint violation either vanishes or incurs a unit cost. -/
def UnitPenalty (P : (V ⊕ E → B) → ℝ) : Prop := ∀ x, P x = 0 ∨ 1 ≤ P x

omit [DecidableEq B] [DecidableEq V] [DecidableEq E] [Fintype B] [Fintype V] [Fintype E] in
theorem penalty_add (hp : UnitPenalty P) (hb : UnitPenalty b) :
    UnitPenalty (fun x => P x + b x) := by
  intro x
  rcases hp x with a|a <;> rcases hb x with c|c <;> [left; right; right; right] <;> linarith

omit [DecidableEq B] [DecidableEq V] [DecidableEq E] [Fintype B] [Fintype V] [Fintype E] in
theorem penalty_sum {I : Type} (s : Finset I) (H : I → (V ⊕ E → B) → ℝ)
    (h : ∀ i, UnitPenalty (H i)) : UnitPenalty (fun x => ∑ i ∈ s, H i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x; simp
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact penalty_add (h i) ih

omit [DecidableEq B] [DecidableEq V] [DecidableEq E] [Fintype B] [Fintype V] [Fintype E] in
theorem UnitPenalty.nonneg (h : UnitPenalty P) (x) : 0 ≤ P x :=
  (h x).elim (fun e => e.ge) (le_trans zero_le_one)

omit [DecidableEq E] in
/-- A penalty and a binary bonus select the minimum energy among the
    valid assignments with the bonus. Every improvement gains exactly
    one ordered unit. See `lem:force`. -/
theorem force_best (lam : Hierarchy L) (penalty : EdgeScore P) (bonus : EdgeScore b)
    (unit : UnitPenalty P) (bit : ∀ t, b t = 0 ∨ b t = 1)
    (hx : Balanced x n) (px : P x = 0) (bx : b x = 0)
    (old : ∀ t, Balanced t n → P t = 0 → b t = 0 → profile L x ≤ profile L t)
    (feas : ∃ t, Balanced t n ∧ P t = 0 ∧ b t = 1) :
    ∃ w : V ⊕ E → V ⊕ E → ℝ, (∀ u v, w u v = w v u) ∧
      FourPoint (fun u v : V => w (.inl u) (.inl v)) ∧
      StrongTriangle (fun u v : V => w (.inl u) (.inl v)) ∧
      Represents (fun u v : V => w (.inl u) (.inl v)) (fun _ => 0) L (fun _ => 1) ∧
      (∃ y : V ⊕ E → B, Balanced y n ∧ cut w y < cut w x) ∧
      ∀ y : V ⊕ E → B, Balanced y n → cut w y < cut w x →
        cut w x - cut w y = 1 ∧ P y = 0 ∧ b y = 1 ∧
        ∀ t, Balanced t n → P t = 0 → b t = 1 → profile L y ≤ profile L t := by
  classical
  let T := univ.filter fun t => Balanced t n ∧ P t = 0 ∧ b t = 1
  obtain ⟨t, ht⟩ := feas
  obtain ⟨q, hq, low⟩ := T.exists_min_image (profile L)
    ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  obtain ⟨cq, pq, bq⟩ := (mem_filter.mp hq).2
  let D := profile L q - profile L x + 1
  let M := 1 + profile L x + |D|
  obtain ⟨w, a, sym, four, strong, rep, val⟩ :=
    realize_score lam ((penalty.scale M).sub (bonus.scale D))
  have base : cut w x = profile L x + a := by rw [val x n hx, px, bx]; ring
  refine ⟨w, sym, four, strong, rep, ⟨q, cq, ?_⟩, fun y hy better => ?_⟩
  · rw [val q n cq, pq, bq, base]
    unfold D
    linarith
  rw [val y n hy, base] at better
  have py : P y = 0 := by
    rcases unit y with eq | pos
    · exact eq
    have nn : 0 ≤ M := by unfold M; linarith [profile_nn L x, abs_nonneg D]
    have huge := mul_le_mul_of_nonneg_left pos nn
    unfold M at huge better
    rcases bit y with e|e <;> rw [e] at better <;>
      linarith [profile_nn L y, abs_nonneg D, le_abs_self D]
  have by' : b y = 1 := by
    rcases bit y with e|e
    · rw [e, py] at better
      linarith [old y hy py e]
    exact e
  have le := low y (mem_filter.mpr ⟨mem_univ _, hy, py, by'⟩)
  rw [py, by'] at better
  unfold D at better
  have eq := profile_step le (by linarith)
  refine ⟨?_, py, by', fun t h p b => eq.trans_le (low t (mem_filter.mpr ⟨mem_univ _, h, p, b⟩))⟩
  rw [base, val y n hy, py, by', eq]
  unfold D
  ring

end BalancedExchange
