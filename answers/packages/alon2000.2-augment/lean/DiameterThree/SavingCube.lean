module

public import DiameterThree.Product

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

/-- Connected graphs of actual maximum degree D can save at least D³/27 additions. -/
theorem cubicSaving (D n : ℕ) (hD : 3 ≤ D) (hn : (D/3+1)^3 ≤ n) :
    ∃ b, ExactWitness n D b ∧ 27*b + D^3 ≤ 27*n := by
  let m := D/3
  have hm : 1 ≤ m := by unfold m; omega
  have hd : D ≤ 3*m + 2 := by unfold m; omega
  have hq : D < (m+1)^3 := by
    have hsq : 3 ≤ (m+1)^2 := by nlinarith
    nlinarith only [hd,Nat.mul_le_mul_left (m+1) hsq]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show (m+1)^3 ≤ n from hn)
  rw [hk]
  refine ⟨m^2+k,saturate ?_ (hq.trans_le (Nat.le_add_right _ _)),?_⟩
  · have h := connectedCube (m+1) k (by omega)
    rw [Nat.add_sub_cancel] at h
    obtain ⟨W,I,G,H,hw,hg,_,hc,hdis,hb,hr⟩ := h
    have hd' : 3*m ≤ D := by unfold m; omega
    exact ⟨W,I,G,H,hw,fun v => (hg v).trans hd',hc,hdis,hb,hr⟩
  nlinarith only [Nat.pow_le_pow_left hd 3,Nat.zero_le m]

end DiameterThree
