module

public import CliqueSubdivisions.ShortPotentialBase

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Short


/-- Upper bounds for the slots made unavailable by discoveries of branches. -/
def loss (D A b : ℕ) := D * (A + A*(4*b) + 2*b)

def trials (A b T : ℕ) := A * (T * (4*b))

structure Budget (D A N K b T J : ℕ) (lam τ ρ : ℝ) : Prop where
  positive : 0 < b
  time : 0 < T
  bridge : 0 < J
  drift : 0 < τ
  small : τ ≤ 1/4
  rate : 0 < lam
  slow : lam ≤ τ/8
  nonneg : 0 ≤ ρ
  rare : ρ ≤ τ*lam/64
  room : 4*trials A b T + 4 ≤ N
  hits : ((loss D A b):ℝ) * 2 ≤ N*ρ
  protect : ((A:ℝ)*b) * 2 ≤ N*ρ
  branches : N*lam + loss D A b ≤ (K:ℝ)
  links : (K + loss D A b)*J ≤ N

def delay (b T : ℕ) (lam τ : ℝ) :=
  2*Real.sqrt ((4*b:ℕ):ℝ) / base lam τ ^ T

def miss (N b J : ℕ) := Real.exp (-((b:ℝ)^2 * J / (8*N)))

def price (A N b T J : ℕ) (lam τ ρ : ℝ) :=
  A*A*miss N b J + A*delay b T lam τ + (2*T:ℝ)*A*ρ +
    (trials A b T:ℝ)*(2*ρ/b)

end Short
end CliqueSubdivisions
