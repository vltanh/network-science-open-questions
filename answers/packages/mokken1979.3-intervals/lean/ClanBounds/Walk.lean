module

public import ClanBounds.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ClanBounds

variable {V : Type}

variable {G : SimpleGraph V} {S U : Set V} {x y z : V} {k l : ℕ}

theorem Near.start (p : Near G S x y k) : x ∈ S := by
  cases k <;> rw [Near] at p <;> exact p.1

theorem stay (hx : x ∈ S) (G : SimpleGraph V) (k : ℕ) : Near G S x x k := by
  induction k with
  | zero => exact ⟨hx, rfl⟩
  | succ k ih => exact ⟨hx, x, Or.inl rfl, ih⟩

theorem Near.pad (p : Near G S x y k) (h : k ≤ l) : Near G S x y l := by
  induction l, h using Nat.le_induction with
  | base => exact p
  | succ l _ ih => exact ⟨p.start, x, Or.inl rfl, ih⟩

theorem Near.trans (p : Near G S x y k) (q : Near G S y z l) :
    Near G S x z (k+l) := by
  induction k generalizing x with
  | zero =>
    rw [Near] at p
    rw [p.2, zero_add]
    exact q
  | succ k ih =>
    rw [Near] at p
    rw [Nat.succ_add, Near]
    obtain ⟨h, v, hv, r⟩ := p
    exact ⟨h, v, hv, ih r⟩

theorem Near.symm (p : Near G S x y k) : Near G S y x k := by
  induction k generalizing x with
  | zero =>
    rw [Near] at p
    rw [← p.2]
    exact stay p.1 _ _
  | succ k ih =>
    rw [Near] at p
    obtain ⟨h, v, hv, r⟩ := p
    exact (ih r).trans (l := 1)
      ⟨r.start, x, hv.imp Eq.symm SimpleGraph.Adj.symm, stay h _ _⟩

theorem Near.liftSet (p : Near G S x y k) (h : S ⊆ U) : Near G U x y k := by
  induction k generalizing x with
  | zero => exact ⟨h p.start, (show x ∈ S ∧ x = y from p).2⟩
  | succ k ih =>
    rw [Near] at p
    obtain ⟨h₁, v, hv, r⟩ := p
    exact ⟨h h₁, v, hv, ih r⟩

theorem Near.restrictClosed (p : Near G U x y k) (hx : x ∈ S)
    (hb : ¬ Boundary G S) : Near G S x y k := by
  induction k generalizing x with
  | zero => exact ⟨hx, (show x ∈ U ∧ x = y from p).2⟩
  | succ k ih =>
    rw [Near] at p
    obtain ⟨_, v, hv, r⟩ := p
    refine ⟨hx, v, hv, ih r ?_⟩
    rcases hv with rfl | ha
    · exact hx
    · exact Classical.byContradiction fun hn => hb ⟨x,hx,v,hn,ha⟩

theorem Near.ball (p : Near G Set.univ x y k)
    (h : ∀ v, Near G Set.univ v y k → v ∈ U) : Near G U x y k := by
  induction k generalizing x with
  | zero => exact ⟨h x p, (show x ∈ Set.univ ∧ x = y from p).2⟩
  | succ k ih =>
    have hx := h x p
    rw [Near] at p
    obtain ⟨_, v, hv, r⟩ := p
    exact ⟨hx, v, hv, ih r fun w q => h w (q.pad (by omega))⟩

theorem Near.down (p : Near G Set.univ x y (k+1)) (hx : x ∈ U)
    (h : ∀ v, Near G Set.univ v y k → v ∈ U) : Near G U x y (k+1) := by
  rw [Near] at p
  obtain ⟨_, v, hv, r⟩ := p
  exact ⟨hx, v, hv, r.ball h⟩

theorem Near.compare (p : Near G S x y k) (f : V → ℕ)
    (hf : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → f a ≤ f b + 1) :
    f x ≤ f y + k := by
  induction k generalizing x with
  | zero =>
    rw [Near] at p
    rw [p.2]
    exact le_rfl
  | succ k ih =>
    rw [Near] at p
    obtain ⟨hx,v,hv,r⟩ := p
    have h := ih r
    rcases hv with rfl | he
    · omega
    · have := hf x hx v r.start he
      omega

end ClanBounds
