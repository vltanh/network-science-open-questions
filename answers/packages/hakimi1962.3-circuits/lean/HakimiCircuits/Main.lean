module

public import HakimiCircuits.Attain
public import HakimiCircuits.Product

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

variable {d : ℕ → ℕ} {V : Finset ℕ} {h D s : ℕ}

/-- The same small pool of degree-list positions supplies both extremizers. -/
theorem restricted_extrema (hd : ListData d V h D s) :
    ∃ P, Offers P V d s ∧ P.card ≤ 2*s*(s+2) ∧
      ∀ up : Bool, ∃ A σ, Fits A σ d V s ∧ Limited P A V σ ∧
        Optimal up (attach A V h (spare A V d σ)) σ d V h D := by
  obtain ⟨P,hp,hc⟩ := offers_small d V s
  refine ⟨P,hp,hc,?_⟩
  intro up
  obtain ⟨A,σ,hopt⟩ := optimum_exists up hd
  obtain ⟨τ,hf,hl,he⟩ := pool_tie up hd hp hopt
  refine ⟨A,τ,hf,hl,hf.complete hd,?_⟩
  intro B ρ hb
  rw [attach_count hd,he]
  exact hopt.2 B ρ hb

end HakimiCircuits
