module

public import DiameterThree.Refute

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

variable {V : Type} [Fintype V]

/-- A diameter three core gives a lower bound on the saving at every larger order. See `thm:transfer`. -/
theorem transfer (V : Type) [Fintype V] (G : SimpleGraph V) (d D n : ℕ)
    (hd : Bounded G d) (hr : Three G) (hle : d ≤ D) (hn : Fintype.card V < n) :
    ∃ b, Witness n D b ∧ b + Fintype.card V + 1 ≤ n + (d+1)^2 := by
  obtain ⟨A,ha,hc⟩ := smallSet V G d hd hr
  let k := n - Fintype.card V - 1
  have e : Fintype.card V + k + 1 = n := by unfold k; omega
  have W := lift V G D (fun v => (hd v).trans hle) hr A ha k
  rw [e] at W
  exact ⟨A.card+k, W, by omega⟩

end DiameterThree
