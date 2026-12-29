module

public import DirectedClan.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DirectedClan

variable {V : Type}

variable {G : V → V → Prop} {S U : Set V} {x y z : V} {k l : ℕ}

theorem Near.start (p : Near G S x y k) : x ∈ S := by
  cases k <;> rw [Near] at p <;> exact p.1

theorem stay (hx : x ∈ S) (G : V → V → Prop) (k : ℕ) : Near G S x x k := by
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

theorem Near.liftSet (p : Near G S x y k) (h : S ⊆ U) : Near G U x y k := by
  induction k generalizing x with
  | zero => exact ⟨h p.start, (show x ∈ S ∧ x = y from p).2⟩
  | succ k ih =>
    rw [Near] at p
    obtain ⟨h₁, v, hv, r⟩ := p
    exact ⟨h h₁, v, hv, ih r⟩

theorem Near.compare (p : Near G S x y k) (f : V → ℕ)
    (hf : ∀ a ∈ S, ∀ b ∈ S, G a b → f a ≤ f b + 1) :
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

theorem Near.enter (p : Near G S x y k) (hne : x ≠ y) :
    ∃ z ∈ S, G z y := by
  induction k generalizing x with
  | zero => exact (hne (show x ∈ S ∧ x = y from p).2).elim
  | succ k ih =>
    rw [Near] at p
    obtain ⟨hx,z,hz,r⟩ := p
    by_cases h : z = y
    · subst z
      exact ⟨x,hx,hz.resolve_left hne⟩
    exact ih r h

theorem Near.leave (p : Near G S x y k) (hne : x ≠ y) :
    ∃ z ∈ S, G x z := by
  induction k with
  | zero => exact (hne (show x ∈ S ∧ x = y from p).2).elim
  | succ k ih =>
    rw [Near] at p
    obtain ⟨_,z,hz,r⟩ := p
    rcases hz with rfl|he
    · exact ih r
    exact ⟨z,r.start,he⟩

def Trace (G : V → V → Prop) (f : ℕ → V) (k : ℕ) :=
  ∀ i < k, f i = f (i+1) ∨ G (f i) (f (i+1))

theorem Near.traceIn (p : Near G S x y k) : ∃ f, Trace G f k ∧ f 0 = x ∧ f k = y ∧ ∀ i ≤ k, f i ∈ S := by
  induction k generalizing x with
  | zero =>
    exact ⟨fun _ => x, fun i hi => by omega, rfl, (show x ∈ S ∧ x = y from p).2,fun _ _ => p.start⟩
  | succ k ih =>
    rw [Near] at p
    obtain ⟨hx,z,hz,r⟩ := p
    obtain ⟨g,hg,h₀,hk,hs⟩ := ih r
    refine ⟨(fun i => Nat.casesOn (motive := fun _ => V) i x g), ?_, rfl, hk, ?_⟩
    · rintro (_|i) hi
      · change x = g 0 ∨ G x (g 0)
        rwa [h₀]
      exact hg i (by omega)
    rintro (_|i) hi
    · exact hx
    exact hs i (by omega)

theorem Near.trace (p : Near G S x y k) : ∃ f, Trace G f k ∧ f 0 = x ∧ f k = y := by
  obtain ⟨f,hf,h₀,hk,_⟩ := p.traceIn
  exact ⟨f,hf,h₀,hk⟩

theorem Trace.segment {f : ℕ → V} (p : Trace G f k) (hs : ∀ i ≤ k, f i ∈ S)
    {i j : ℕ} (h : i ≤ j) (hj : j ≤ k) : Near G S (f i) (f j) (j-i) := by
  induction j, h using Nat.le_induction with
  | base =>
    exact stay (hs _ hj) _ _
  | succ j h ih =>
    have ht : Near G S (f j) (f (j+1)) 1 :=
      ⟨hs j (by omega), f (j+1), p j (by omega), stay (hs _ hj) _ _⟩
    exact ((ih (by omega)).trans ht).pad (by omega)

theorem Trace.whole {f : ℕ → V} (p : Trace G f k) (hs : ∀ i ≤ k, f i ∈ S) :
    Near G S (f 0) (f k) k := p.segment hs (Nat.zero_le _) le_rfl

end DirectedClan
