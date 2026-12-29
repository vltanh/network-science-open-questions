module

public import FiberBound.VMarginalDefs

public section

open Finset FiberBound FiberBound.Virtual FiberBound.Virtual.Marginal
open scoped Classical

namespace FiberBoundChallenge

theorem queryWindow {A H I G : Type} [Fintype A] [Fintype H] [Fintype I] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (q : I → G) :
    ∃ (B : Window A) (T : H → I → Slot B H), covers R B ∧ table e q T := by sorry

theorem marginalExact {A H I G : Type} [Fintype A] [Fintype H] [Fintype I] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (q : I → G) (B : Window A) (hb : covers R B)
    (T : H → I → Slot B H) (hT : table e q T) :
    IsCompact (program T) ∧ closure (finiteLaws e q) = program T ∧
      closure (laws e q) = program T := by sorry

theorem signedOptimum {A H I G : Type} [Fintype A] [Fintype H] [Fintype I] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (q : I → G) (B : Window A) (hb : covers R B)
    (T : H → I → Slot B H) (hT : table e q T) (c : Shape I → ℚ) :
    ∃ (b : ℚ) (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ),
      balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)) ∧
      (b:ℝ) = ∑ o, (c o:ℝ) * readout T (fun s => w s) o ∧
      IsGreatest (payoffs c (program T)) b ∧ IsLUB (payoffs c (finiteLaws e q)) b ∧
      IsLUB (payoffs c (laws e q)) b := by sorry

end FiberBoundChallenge
