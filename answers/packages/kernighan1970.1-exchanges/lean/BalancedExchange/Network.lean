module

public import BalancedExchange.Optimal

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {L C : Finset (Finset V)} {S T : Finset V} {i j : B} {u v : V}
  {c : Finset V → ℝ} {h : V → B → ℝ} {π : B → ℝ} {τ : Finset V → B → ℝ}

abbrev Node (V B : Type) := V ⊕ (B × Finset (Finset V))
abbrev Arc (V B : Type) := ((V × B) × Bool) ⊕ ((Finset V × B) × Bool)

def tailNode (L : Finset (Finset V)) : Arc V B → Node V B
  | .inl ((v,_),true) => .inl v
  | .inl ((v,i),false) => .inr (i,above L v)
  | .inr ((S,i),true) => .inr (i,cone L S)
  | .inr ((S,i),false) => .inr (i,(cone L S).erase S)

def headNode (L : Finset (Finset V)) : Arc V B → Node V B
  | .inl ((v,i),true) => .inr (i,above L v)
  | .inl ((v,_),false) => .inl v
  | .inr ((S,i),true) => .inr (i,(cone L S).erase S)
  | .inr ((S,i),false) => .inr (i,cone L S)

def arcCost (p : V → B) (c : Finset V → ℝ) (h : V → B → ℝ) : Arc V B → ℝ
  | .inl ((v,i),true) => h v i
  | .inl ((v,i),false) => -h v i
  | .inr ((S,i),true) => c S * (2 * (countAt p S i : ℝ) + 1)
  | .inr ((S,i),false) => -(c S * (2 * (countAt p S i : ℝ) - 1))

def allArcs (L : Finset (Finset V)) : Finset (Arc V B) :=
  (univ ×ˢ univ).disjSum ((L ×ˢ univ) ×ˢ univ)

def enabled (p : V → B) : Arc V B → Bool
  | .inl ((v,i),false) => decide (p v = i)
  | _ => true

def network (L : Finset (Finset V)) (p : V → B) : Finset (Arc V B) :=
  (allArcs L).filter fun e => enabled p e

omit [DecidableEq V] in
theorem member_forward (L : Finset (Finset V)) (p : V → B) (v : V) (i : B) :
    Sum.inl ((v,i),true) ∈ network L p := by
  rw [network, mem_filter, allArcs, inl_mem_disjSum]
  simp [enabled]

omit [DecidableEq V] in
theorem member_reverse :
    Sum.inl ((v,i),false) ∈ network L p ↔ p v = i := by
  rw [network, mem_filter, allArcs, inl_mem_disjSum]
  simp [enabled]

omit [DecidableEq V] in
theorem member_path (hs : S ∈ L) (p : V → B) (i : B) (b : Bool) :
    Sum.inr ((S,i),b) ∈ network L p := by
  rw [network, mem_filter, allArcs, inr_mem_disjSum]
  simp [enabled, hs]

theorem conservative_cert (lam : Hierarchy L)
    (ok : Conservative (network L p) (tailNode L) (headNode L) (arcCost p c h)) :
    ∃ π τ, Certificate L c h p π τ := by
  obtain ⟨φ, bd⟩ := prices_iff.mp ok
  let ψ (i : B) (C : Finset (Finset V)) := φ (Sum.inr (i,C))
  let τ (S : Finset V) (i : B) := ψ i ((cone L S).erase S) - ψ i (cone L S)
  refine ⟨fun i => ψ i ∅, τ, ?_, ?_⟩
  · intro S hs i
    have back := bd _ (member_path hs p i false)
    have go := bd _ (member_path hs p i true)
    simp only [tailNode, headNode, arcCost] at back go
    exact ⟨by unfold τ ψ; linarith, go⟩
  · intro v i
    have same (b : B) : pathPrice L τ v b = ψ b ∅ - ψ b (above L v) :=
      above_price lam (ψ b) v
    have go := bd _ (member_forward L p v i)
    have back := bd _ (member_reverse.mpr (show p v = p v from rfl))
    simp only [tailNode, headNode, arcCost] at back go
    rw [same, same]
    unfold ψ
    linarith

end BalancedExchange
