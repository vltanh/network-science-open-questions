module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Maximal cliques in k-plexes

A tuple of labelled cliques has arbitrary weights on either side of a vertex cut.
Complement neighborhoods give an exact criterion for prescribed intersections.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PlexCliques

variable {V I : Type}

/-- The degree bound of Seidman and Foster. -/
def Plex [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ x, Fintype.card V - k ≤ G.degree x

/-- A neighbor in the complement belongs to the indicated set. -/
def hit (G : SimpleGraph V) (A : Set V) (x : V) : Prop :=
  ∃ y ∈ A, Gᶜ.Adj x y

/-- X is a boundary on the S side of the cut in the complement. -/
def Boundary (G : SimpleGraph V) (S : Set V) (X : Finset V) : Prop :=
  (↑X : Set V) ⊆ S ∧ ∀ x ∈ S, ∀ y ∉ S, Gᶜ.Adj x y → x ∈ X

/-- A tuple of partial selections on each side, forming maximal cliques. -/
def Accept (G : SimpleGraph V) (S : Set V) (A B : I → Set V) : Prop :=
  ∀ i, A i ⊆ S ∧ B i ⊆ Sᶜ ∧ Maximal G.IsClique (A i ∪ B i)

/-- Zero means selected, one covered by a selected neighbor, two still waiting. -/
def mark (G : SimpleGraph V) (A : Set V) (x : V) : Fin 3 :=
  if x ∈ A then 0 else if hit G A x then 1 else 2

def Left (G : SimpleGraph V) (S : Set V) (X : Finset V) (σ : I → X → Fin 3)
    (A : I → Set V) : Prop :=
  ∀ i, A i ⊆ S ∧ G.IsClique (A i) ∧
    (∀ x ∈ S, x ∉ X → x ∉ A i → hit G (A i) x) ∧
    ∀ x : X, σ i x = mark G (A i) x

def Right (G : SimpleGraph V) (S : Set V) (X : Finset V) (σ : I → X → Fin 3)
    (B : I → Set V) : Prop :=
  ∀ i, B i ⊆ Sᶜ ∧
    (∀ x : X, (σ i x = 0 → ¬hit G (B i) x) ∧ (σ i x = 2 → hit G (B i) x)) ∧
    ∀ x ∉ S, x ∈ B i ↔ ¬hit G (B i) x ∧ ¬∃ y : X, σ i y = 0 ∧ Gᶜ.Adj x y

/-- A rectangle cover may contain overlaps. -/
def Cover {M : Type} (G : SimpleGraph V) (S : Set V)
    (L R : M → (I → Set V) → Prop) : Prop :=
  ∀ A B, Accept G S A B ↔ ∃ m, L m A ∧ R m B

/-- The complement consists of disjoint paths of order six. -/
def chains (n : ℕ) : SimpleGraph (Fin n × Fin 6) :=
  (⟨fun x y ↦ x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val),
    ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩, ⟨fun x h ↦ Or.elim h.2 (Nat.succ_ne_self x.2.val) (Nat.succ_ne_self x.2.val)⟩⟩ :
    SimpleGraph (Fin n × Fin 6))ᶜ

def firstHalf (n : ℕ) : Set (Fin n × Fin 6) := {x | x.2.val < 3}

def ports (n : ℕ) : Finset (Fin n × Fin 6) :=
  univ.image (fun x ↦ (x, 2))

/-- Common neighbors outside the prescribed intersection. -/
def residual (G : SimpleGraph V) (U : Set V) : Set V :=
  {x | x ∉ U ∧ ¬hit G U x}

/-- A colorable total dominating set in the complement on the residual vertices. -/
def Palette (G : SimpleGraph V) (U : Set V) (r : ℕ) : Prop :=
  ∃ D : Set V, D ⊆ residual G U ∧
    (∀ x ∈ residual G U, hit G D x) ∧
    ∃ c : V → Fin r, ∀ x ∈ D, ∀ y ∈ D, Gᶜ.Adj x y → c x ≠ c y

def Closed (G : SimpleGraph V) (U : Set V) : Prop :=
  G.IsClique U ∧ ∀ x ∈ residual G U, hit G (residual G U) x

/-- Common intersection of an indexed tuple. Repetitions are allowed. -/
def Realized (G : SimpleGraph V) (U : Set V) (r : ℕ) : Prop :=
  ∃ C : Fin r → Set V, (∀ i, Maximal G.IsClique (C i)) ∧
    ∀ x, x ∈ U ↔ ∀ i, x ∈ C i

/-- The complement is a clique of centers with one private leaf at each center. -/
def corona (d : ℕ) : SimpleGraph (Fin d × Bool) :=
  (⟨fun x y ↦ x ≠ y ∧ (x.1 = y.1 ∨ (x.2 = true ∧ y.2 = true)),
    ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm And.symm⟩⟩,
    ⟨fun _ h ↦ h.1 rfl⟩⟩ : SimpleGraph (Fin d × Bool))ᶜ

end PlexCliques

open PlexCliques

namespace PlexCliquesChallenge

theorem rectangles {V I : Type} {G : SimpleGraph V} {S : Set V} {X : Finset V}
    (cut : Boundary G S X) (A B : I → Set V) :
    (Accept G S A B ↔ ∃ σ, Left G S X σ A ∧ Right G S X σ B) ∧
    ∀ σ τ, Left G S X σ A → Left G S X τ A → σ = τ := by sorry

theorem weighted {V I R : Type} [Fintype V] [Fintype I] [Semiring R]
    {G : SimpleGraph V} {S : Set V} {X : Finset V}
    (cut : Boundary G S X) (f g : (I → Set V) → R) :
    (∑ C ∈ univ.filter (fun C : I → Set V ↦ ∀ i, Maximal G.IsClique (C i)),
      f (fun i ↦ C i ∩ S) * g (fun i ↦ C i ∩ Sᶜ)) =
    ∑ σ : I → X → Fin 3, (∑ A ∈ univ.filter (Left G S X σ), f A) *
      (∑ B ∈ univ.filter (Right G S X σ), g B) := by sorry

theorem sharpCover (n r : ℕ) :
    Plex (chains n) 3 ∧ Boundary (chains n) (firstHalf n) (ports n) ∧ #(ports n) = n ∧
    ∀ {M : Type} [Fintype M]
      (L R : M → (Fin r → Set (Fin n × Fin 6)) → Prop),
      Cover (chains n) (firstHalf n) L R → 3 ^ (r * n) ≤ Fintype.card M := by sorry

theorem colors {V : Type} [Fintype V] (G : SimpleGraph V) (U : Set V)
    {r : ℕ} (hr : 0 < r) :
    Realized G U r ↔ G.IsClique U ∧ Palette G U r := by sorry

theorem threshold {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hd : 2 ≤ d) (hg : Plex G (d + 1)) (U : Set V) :
    Realized G U d ↔ Closed G U := by sorry

theorem three {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hg : Plex G 3) :
    (∀ A B, Maximal G.IsClique A → Maximal G.IsClique B → A ≠ B →
      (A ∩ B).Nonempty) ↔ ∃ x, ∀ y, x ≠ y → G.Adj x y := by sorry

theorem sharpArity {d : ℕ} (hd : 2 ≤ d) :
    Plex (corona d) (d + 1) ∧ Realized (corona d) ∅ d ∧
    Maximal (corona d).IsClique {x | x.2 = false} ∧
    ∀ (r : ℕ) (C : Fin r → Set (Fin d × Bool)),
      (∀ i, Maximal (corona d).IsClique (C i)) →
      (∀ x, ¬∀ i, x ∈ C i) →
      d ≤ r ∧ ((∃ i, C i = {x | x.2 = false}) → d < r) := by sorry

end PlexCliquesChallenge
