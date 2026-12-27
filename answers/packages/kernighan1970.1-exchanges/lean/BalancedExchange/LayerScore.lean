module

public import BalancedExchange.EdgeScore

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B E : Type} [DecidableEq V] [DecidableEq B] [DecidableEq E]
  [Fintype V] [Fintype B] [Fintype E] {x y : V ⊕ E → B} {L : Finset (Finset V)} {n : ℕ}

/-- The sum of the squared loads over the ordinary clusters. -/
def profile (L : Finset (Finset V)) (x : V ⊕ E → B) : ℝ :=
  energy L (fun _ => 1) (x ∘ Sum.inl)

omit [DecidableEq E] [Fintype E] in
theorem profile_nat (L : Finset (Finset V)) (x : V ⊕ E → B) :
    ∃ m : ℕ, profile L x = m := by
  refine ⟨∑ S ∈ L, ∑ i, #(S ∩ block (x ∘ Sum.inl) i) ^ 2, ?_⟩
  simp [profile, energy, square]

omit [DecidableEq E] [Fintype E] in
theorem profile_nn (L : Finset (Finset V)) (x : V ⊕ E → B) : 0 ≤ profile L x := by
  obtain ⟨m, eq⟩ := profile_nat L x
  rw [eq]
  positivity

omit [DecidableEq E] [Fintype E] in
theorem profile_step (ge : profile L x ≤ profile L y)
    (lt : profile L y < profile L x + 1) : profile L y = profile L x := by
  obtain ⟨m, eq⟩ := profile_nat L x
  obtain ⟨l, eq'⟩ := profile_nat L y
  rw [eq, eq'] at ge lt ⊢
  have a : m ≤ l := by exact_mod_cast ge
  have b : l < m+1 := by exact_mod_cast lt
  exact_mod_cast (show l = m by omega)

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype B] [DecidableEq B] in
theorem split_assignment (x : V ⊕ E → B) :
    Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
  funext v
  cases v <;> rfl

omit [DecidableEq E] in
theorem ordinary_profile (L : Finset (Finset V)) (hx : Balanced x n) :
    let w := template (fun _ => 0) L (fun _ => 1)
    cut (combined w (fun _ _ => 0) (fun _ _ => 0)) x =
      (∑ u, ∑ v, w u v) + profile L x := by
  intro w
  have rep : Represents w (fun _ => 0) L (fun _ => 1) := fun _ _ _ => rfl
  have h := split_formula rep (show Balanced (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) n by
      rwa [split_assignment]) (fun _ _ => 0) (fun _ _ => 0)
  rw [split_assignment] at h
  simpa [cut, loadCost, residualFee, profile, w] using h

omit [DecidableEq E] in
/-- Add an affine score of exceptional incidences to a hierarchy.
    The new terms leave all ordinary pairs unchanged. See `lem:edge-score`. -/
theorem realize_score {F : (V ⊕ E → B) → ℝ} (lam : Hierarchy L) (score : EdgeScore F) :
    ∃ (w : V ⊕ E → V ⊕ E → ℝ) (a : ℝ),
      (∀ u v, w u v = w v u) ∧ FourPoint (fun u v : V => w (.inl u) (.inl v)) ∧
      StrongTriangle (fun u v : V => w (.inl u) (.inl v)) ∧
      Represents (fun u v : V => w (.inl u) (.inl v)) (fun _ => 0) L (fun _ => 1) ∧
      ∀ x n, Balanced x n → cut w x = profile L x + F x + a := by
  obtain ⟨f, b, sym, zero, val⟩ := score
  let w := template (fun _ => 0) L (fun _ => 1)
  let h := combined w (fun (_ : V) (_ : E) => 0) (fun _ _ => 0)
  have commute (u v : V) : w u v = w v u := by
    simp only [w, template]
    congr 1
    exact sum_congr rfl fun S _ => by split_ifs <;> grind
  have rep : Represents w (fun _ => 0) L (fun _ => 1) := fun _ _ _ => rfl
  have nn : ∀ S ∈ L, 0 ≤ (1:ℝ) := fun _ _ => zero_le_one
  refine ⟨fun u v => h u v + f u v, (∑ u, ∑ v, w u v) + b, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp only
    rw [sym u v]
    congr 1
    cases u <;> cases v <;> first | rfl | apply commute
  · simp only [zero, add_zero, h, combined]
    exact four_of_rep commute rep lam nn
  · simp only [zero, add_zero, h, combined]
    exact flat_triangle commute rep lam nn
  · simp only [zero, add_zero, h, combined]
    exact rep
  · intro x n hx
    rw [cut_add, val]
    have hh : cut h x = (∑ u, ∑ v, w u v) + profile L x := ordinary_profile L hx
    rw [hh]
    ring

end BalancedExchange
