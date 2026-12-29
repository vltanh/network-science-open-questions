module

public import DisjointDensity.LiftDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {I V U : Type}

def shuffle (τ : Equiv.Perm I) : Kernel I := fun i j => if τ i = j then 1 else 0

def cloud [Fintype I] (v : I → U) (a : U) := (univ : Finset I).filter (fun i => v i = a)

def project [Fintype I] (v : I → U) : Kernel I :=
  fun i j => if v j = v i then 1 / (#(cloud v (v i)) : ℝ) else 0

def countDarts [Fintype I] (v : I → U) (τ : Equiv.Perm I) : Kernel U :=
  fun a b => ∑ i, (if v i = a then (if v (τ i) = b then 1 else 0) else 0)

def MaxFraction [Fintype I] [Fintype U] (v : I → U) (τ : Equiv.Perm I) (γ : ℝ) :=
  (∀ X : Finset U, 2 * rectangle (countDarts v τ) X Xᶜ ≤ γ * Fintype.card I) ∧
  (∃ X : Finset U, 2 * rectangle (countDarts v τ) X Xᶜ = γ * Fintype.card I)

def sheets (H : Kernel V) : Kernel (Bool × V) :=
  fun p q => if p.1 = q.1 then H p.2 q.2 else 0

def exchange (V : Type) : Equiv.Perm (Bool × V) where
  toFun p := (!p.1, p.2)
  invFun p := (!p.1, p.2)
  left_inv := by rintro ⟨b,i⟩; simp
  right_inv := by rintro ⟨b,i⟩; simp

def Realizes [Fintype V] (H R : Kernel V) (γ : ℝ) : Prop :=
  Stochastic H ∧ (∀ i, H i i = 0) ∧ Stochastic R ∧ CutBound H γ ∧
    ∃ S : Finset V, 2 * #S = Fintype.card V ∧
      2 * rectangle H S Sᶜ = γ * Fintype.card V ∧ rectangle R S Sᶜ = #S

def SpectralBound [Fintype V] (G : Arc V) (b : ℝ) : Prop :=
  ∀ f : V → ℝ, ∑ i, f i = 0 → |form (adjacency G) f f| ≤ b * (length₂ f) ^ 2

def Sandwich [Fintype V] (G : Arc V) (lo hi : ℝ) : Prop :=
  Upper G hi ∧ ∃ S : Finset V, 2 * #S = Fintype.card V ∧
    lo * scale S Sᶜ ≤ (edges G S Sᶜ : ℝ)

def massScale (K : Type) [Fintype K] (d : ℝ) := d * Fintype.card K

def liftError (K : Type) [Fintype K] (D : ℕ) (d δ : ℝ) :=
  massScale K d * (3 * δ) + D * Real.sqrt (Fintype.card K)

end DisjointDensity
