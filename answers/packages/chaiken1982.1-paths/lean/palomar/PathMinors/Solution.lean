module

public import PathMinors.Universal

public section
open Finset Equiv
open PathMinors
open scoped Classical

namespace PathMinorsChallenge

variable {V R : Type} [CommRing R] [Fintype V]

theorem split (i j : V) (F : List V → R) :
    (∑ l ∈ words i j, F l) =
      (if i = j then F [] else 0) + ∑ k, ∑ l ∈ simple k j, F (k :: l) := by
  exact PathMinors.split i j F

theorem local_cancel (A : Matrix V V R) (D : V → V → Prop) (i j : V) :
    (∑ l ∈ tips D i j, signed A i l) =
      paths A i j - ∑ k, if D i k then A i k * paths A k j else 0 := by
  exact PathMinors.local_cancel A D i j

theorem mark_det (A : Matrix V V R) {D : V → V → Prop} (h : Acyclic D) :
    (Matrix.of (edge A D)).det = 1 := by
  exact PathMinors.mark_det A h

theorem all_minors (A : Matrix V V R) {D : V → V → Prop} (h : Acyclic D)
    (U : Finset V) (τ : Perm V) : minor (paths A) U τ = diagrams A D U τ := by
  exact PathMinors.all_minors A h U τ

theorem increasing (D : V → V → Prop) (r : V → ℕ) (up : ∀ i j, D i j → r i < r j) :
    Acyclic D := by
  exact PathMinors.increasing D r up

theorem acyclic_minors (A : Matrix V V R) (D : V → V → Prop) (r : V → ℕ)
    (up : ∀ i j, D i j → r i < r j) (supp : ∀ i j, A i j ≠ 0 → D i j)
    (U : Finset V) (τ : Perm V) : minor (paths A) U τ = linking A D U τ := by
  exact PathMinors.acyclic_minors A D r up supp U τ

theorem next_step (f : Perm V) (w : V → R) {i j : V} (ne : i ≠ j) :
    paths (cycle f w) i j = w i * paths (cycle f w) (f i) j := by
  exact PathMinors.next_step f w ne

theorem return_weight {f : Perm V} (h : Circuit f) (w : V → R) (i : V) :
    w i * paths (cycle f w) (f i) i = ∏ x, w x := by
  exact PathMinors.return_weight h w i

theorem cut_acyclic {f : Perm V} (h : Circuit f) (z : V) : Acyclic (cut f z) := by
  exact PathMinors.cut_acyclic h z

theorem cycle_minors {f : Perm V} (h : Circuit f) (w : V → R)
    (U : Finset V) (τ : Perm V) {a : V} (ha : a ∈ U) :
    minor (paths (cycle f w)) U τ =
      (1 - ∏ x, w x) ^ (#U - 1) * linking (cycle f w) (cut f (τ a)) U τ := by
  exact PathMinors.cycle_minors h w U τ ha

theorem full_cycle {f : Perm V} (h : Circuit f) (w : V → R) :
    (paths (cycle f w)).det = (1 - ∏ x, w x) ^ (Fintype.card V - 1) := by
  exact PathMinors.full_cycle h w

variable {I J : Type} [Fintype I] [Fintype J]

theorem bottleneck {K : Type} [Fintype K] (C : Matrix I J R) (s : K → I) (t : K → J)
    (l : K → List (Layer I J)) (p : Routing (network C) (src ∘ s) (dst ∘ t) l) :
    Fintype.card K ≤ 2 := by
  exact PathMinors.bottleneck C s t l p

theorem two_gates (C : Matrix I J R) (i : I) (j : J) :
    transfer C i j = 2 * (1 + ∑ y ∈ univ.erase j, ∑ x ∈ univ.erase i, C x y) := by
  exact PathMinors.two_gates C i j

theorem universal (H : Matrix I J R) :
    (transfer (border H)).submatrix some some = (2 : R) • H := by
  exact PathMinors.universal H

theorem unweighted (I : Type) [Fintype I] :
    (transfer (1 : Matrix I I ℤ)).det =
      2 ^ Fintype.card I * (1 + Fintype.card I * ((Fintype.card I : ℤ) - 1)) := by
  exact PathMinors.unweighted I

end PathMinorsChallenge
