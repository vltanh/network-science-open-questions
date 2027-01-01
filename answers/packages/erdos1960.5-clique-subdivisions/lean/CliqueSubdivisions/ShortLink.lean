module

public import CliqueSubdivisions.ShortLinkAttempt

@[expose] public section

namespace CliqueSubdivisions.Short

open Finset Arms
open scoped BigOperators Classical

noncomputable section

variable {I Ω : Type}
variable [DecidableEq I] {P : Ω → I → I} {H : Finset Ω} {R Z X Y : Finset I}
  {τ : I → I} {N b J : ℕ}

theorem link_bound (h : Law P H R)
    (hz : Z ⊆ R) (ht : ∀ i ∈ Z, τ i ∈ Z ∧ τ (τ i) = i ∧ τ i ≠ i)
    (hx : X ⊆ R) (hy : Y ⊆ R) (hxy : Disjoint X Y)
    (hxz : Disjoint X Z) (hyz : Disjoint Y Z)
    (hb : 0 < b) (hj : 0 < J) (hX : 2*b ≤ X.card) (hY : b ≤ Y.card)
    (hN : R.card ≤ N) (hd : (R.card - Z.card)*J ≤ N) :
    mass H (fun ω => ¬ ∃ i ∈ X, ∃ j ∈ Y, Link (P ω) τ Z i j (J+1)) ≤
      H.card * Real.exp (-((b:ℝ)^2 * J / (8*N))) := by
  have hp : Pool τ Z Y Z R X N J := ⟨Subset.rfl,hz,ht,hx,hy,hxy,hxz,hyz,hN,hd⟩
  have hn : 0 < N := (Nat.mul_pos (hb.trans_le (hY.trans hp.size)) hj).trans_le hd
  have hu := iterate P τ Z Y N b J hb hY hn b h hp hX
  refine (mass_mono ?_).trans (hu.trans_eq ?_)
  · intro ω _ he i hi j hj hlink
    exact he ⟨i,hi,j,hj,hlink⟩
  unfold cost
  rw [show -(b:ℝ) * J * (b / (8*N:ℝ)) = -((b:ℝ)^2 * J / (8*N:ℝ)) by ring]

end

end CliqueSubdivisions.Short
