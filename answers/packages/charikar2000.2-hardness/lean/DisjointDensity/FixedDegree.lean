module

public import DisjointDensity.RowMatch

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V : Type}

local instance (priority := high) : DecidableEq (V × Bool) := Classical.typeDecidableEq _

theorem paddedConnected [Fintype V] (F : Arc V) : Connected (padCompl F) := by
  rintro X ⟨v,hv⟩ ⟨w,hw⟩
  by_cases h : (v.1,true) ∈ X
  · exact ⟨_,h,_,hw,fun he => mem_compl.mp hw (he ▸ h), fun hc => by cases hc.1⟩
  · exact ⟨_,hv,_,mem_compl.mpr h,fun he => h (he ▸ hv), fun hc => by cases hc.2.1⟩

/-- The Max Cut test with a connected bipartite regular complement.
See `thm:fixedDegree`. -/
theorem fixedDegree (V : Type) [Fintype V] [Nonempty V] (F : Arc V) (hh : Simple F)
    (k b : ℕ) (hk : 3 ≤ k) (hb : b ≤ (Fintype.card V)^2) :
    let a := Fintype.card V
    let w := 3*a^2 + k
    let M := a*(2*w)^2
    let W := Grid (V × Bool) (Fin w × Bool)
    ∃ G : Arc W, Fintype.card W = 2*M ∧ Simple G ∧ Regular G (2*M-k-1) ∧
      Bipartite (nonedges G) ∧ Connected (nonedges G) ∧ Regular (nonedges G) k ∧
      (AtLeast G (M^2 - 2*(a^2-b)) M ↔ ∃ X : Finset V, b ≤ edges F X Xᶜ) := by
  let a := Fintype.card V
  let w := 3*a^2 + k
  let M := a*(2*w)^2
  let I := Fin w × Bool
  have ha : 1 ≤ a := Fintype.card_pos
  have hn : Fintype.card (V × Bool) = 2*a := by simp [a,Nat.mul_comm]
  have hw : k ≤ w := Nat.le_add_left _ _
  have hv : Fintype.card (V × Bool) ≤ w := by rw [hn]; unfold w; nlinarith
  have hi : Fintype.card I = 2*w := by simp [I,Nat.mul_comm]
  have hm : 5*(a^2-b) < 2*w := by unfold w; omega
  obtain ⟨J,hJ,hk',hp,hc⟩ := rowConstruction _ _ (pad_simple hh) w k hk hw hv
  obtain ⟨ho,hg,hr,hbi,ht⟩ := rowGap _ _ _ J hJ a (a^2-b) (2*w) M ha hn hi hm rfl k hk' hp
  obtain ⟨_,_,he⟩ := complementDegree hJ.1 hk'
  refine ⟨nonedges J,ho,hg,hr,hbi,?_,?_,ht.trans (pad_bisects F b hb)⟩
  · rw [he]
    exact hc (paddedConnected F)
  · rw [he]
    exact hk'

end DisjointDensity
