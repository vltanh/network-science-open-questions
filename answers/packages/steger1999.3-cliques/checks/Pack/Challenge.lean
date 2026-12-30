module

public import Joint

@[expose] public section
set_option autoImplicit false
open Finset EdgeOrders RankTilt RegularOrders Filter Topology
open EdgeOrders.Profiles
open scoped Classical
noncomputable section

namespace CliqueOrders

theorem packedLower (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (hw : regularEnumeration n d m) (u : ℝ) (hu : 0 < u)
    (hcrit : 3*degreeMean u = 2*Real.log (series 0 u)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 1) ∧
      ∀ᶠ i in atTop, ∀ G ∈ targets (n i) (d i),
        ∀ B : Finset (Finset (Fin (n i))),
        (∀ D ∈ B, D.card = d i ∧ cliqueOn G D) →
        (↑B : Set _).PairwiseDisjoint (inside G) →
        let w := ((targets (n i) (d i)).card:ℝ)*finish G G
        a i + κ*B.card*Real.exp (degreeMean u *
          (d i - multiplier u*Real.sqrt (n i) - multiplier u^2*Real.log (d i))) ≤ w ∧
        w ≤ w/successMass (n i) (d i) := by
  sorry

theorem connectedFamily (n d b : ℕ) (hd : 2 ≤ d) (he : Even (n*d))
    (hm : d+b*(d-1) < n) (hb : b*d ≤ n) :
    ∃ G ∈ targets n d, robust G d ∧ ∃ B : Finset (Finset (Fin n)),
      B.card = b ∧ (∀ D ∈ B, D.card = d ∧ cliqueOn G D) ∧
        (↑B : Set (Finset (Fin n))).PairwiseDisjoint id ∧ (↑B : Set _).PairwiseDisjoint (inside G) := by
  sorry

end CliqueOrders
