module

public import BalancedExchange.Distant

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B E : Type} [DecidableEq V] [DecidableEq B] [DecidableEq E]
  [Fintype V] [Fintype B] [Fintype E] {x y : V ⊕ E → B} {L : Finset (Finset V)} {n : ℕ}
  {F G : (V ⊕ E → B) → ℝ}

/-- A score represented up to a constant by a symmetric cut whose
    ordinary pairs have zero cost. -/
def EdgeScore (F : (V ⊕ E → B) → ℝ) : Prop :=
  ∃ (w : V ⊕ E → V ⊕ E → ℝ) (a : ℝ),
    (∀ u v, w u v = w v u) ∧ (∀ u v : V, w (.inl u) (.inl v) = 0) ∧
    ∀ x, cut w x = F x + a

omit [DecidableEq V] [DecidableEq E] [Fintype B] in
theorem constant_score (b : ℝ) : EdgeScore (fun _ : V ⊕ E → B => b) := by
  refine ⟨fun _ _ => 0, -b, fun _ _ => rfl, fun _ _ => rfl, fun x => ?_⟩
  simp [cut]

omit [DecidableEq V] [DecidableEq E] [Fintype B] in
theorem cut_add (w z : V ⊕ E → V ⊕ E → ℝ) (x : V ⊕ E → B) :
    cut (fun u v => w u v + z u v) x = cut w x + cut z x := by
  simp only [cut, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split <;> simp

omit [DecidableEq V] [DecidableEq E] [Fintype B] in
theorem EdgeScore.add (a : EdgeScore F) (b : EdgeScore G) :
    EdgeScore (fun x => F x + G x) := by
  obtain ⟨w, m, sw, zw, hw⟩ := a
  obtain ⟨z, n, sz, zz, hz⟩ := b
  refine ⟨fun u v => w u v + z u v, m+n, fun u v => by dsimp only; rw [sw u, sz u],
    fun u v => by dsimp only; rw [zw, zz, zero_add], fun x => ?_⟩
  rw [cut_add, hw, hz]
  ring

omit [DecidableEq V] [DecidableEq E] [Fintype B] in
theorem EdgeScore.scale (a : EdgeScore F) (b : ℝ) :
    EdgeScore (fun x => b * F x) := by
  obtain ⟨w, m, sw, zw, hw⟩ := a
  refine ⟨fun u v => b * w u v, b*m, fun u v => by dsimp only; rw [sw u],
    fun u v => by dsimp only; rw [zw, mul_zero], fun x => ?_⟩
  rw [← mul_add, ← hw]
  simp only [cut, Finset.mul_sum]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split <;> simp

omit [DecidableEq V] [DecidableEq E] [Fintype B] in
theorem EdgeScore.sub (a : EdgeScore F) (b : EdgeScore G) :
    EdgeScore (fun x => F x - G x) := by
  simpa [sub_eq_add_neg] using a.add (b.scale (-1))

omit [DecidableEq V] [DecidableEq E] [Fintype B] in
theorem score_sum {I : Type} (s : Finset I) (H : I → (V ⊕ E → B) → ℝ)
    (h : ∀ i, EdgeScore (H i)) : EdgeScore (fun x => ∑ i ∈ s, H i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constant_score (V := V) (E := E) (B := B) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

/-- The endpoints have the same label. -/
def together (x : V ⊕ E → B) (u v : V ⊕ E) : ℝ := if x u = x v then 1 else 0

omit [Fintype B] in
theorem score_atom (e : E) (v : V ⊕ E) :
    EdgeScore (fun x : V ⊕ E → B => together x (.inr e) v) := by
  let w (a b u v : V ⊕ E) : ℝ := if u = a then if v = b then -1/2 else 0 else 0
  have pair (a b : V ⊕ E) (x : V ⊕ E → B) :
      cut (w a b) x = if x a = x b then 0 else -1/2 := by
    rw [cut, sum_eq_single_of_mem a (mem_univ _), sum_eq_single_of_mem b (mem_univ _)]
    · simp [w]
    · intro u _ ne
      simp [w, ne]
    · intro u _ ne
      simp [w, ne]
  refine ⟨fun u t => w (.inr e) v u t + w v (.inr e) u t, -1, ?_, ?_, ?_⟩
  · intro u t
    simp only [w]
    split_ifs <;> grind
  · intro u t
    simp [w]
  · intro x
    simp only [cut_add, pair, together]
    split_ifs <;> grind

end BalancedExchange
