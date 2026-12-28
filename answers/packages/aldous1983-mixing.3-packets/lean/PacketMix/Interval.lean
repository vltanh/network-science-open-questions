module

public import PacketMix.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PacketMix

variable {V : Type} [Fintype V]

/-- Moving a cut by one gap realizes a cycle on the joint interval. See `lem:slide`. -/
theorem slide (i j b x : ℕ) (hi : i ≤ b) (hj : b + 1 < j) :
    packet i j (b+1) (packet i j b x) = rotate i j x := by
  unfold packet rotate
  split_ifs <;> omega

/-- Two cycles with consecutive left endpoints differ by an endpoint swap. See `lem:exchange`. -/
theorem exchange (i j x : ℕ) (h : i < j) :
    rotate (i+1) j (swap i j x) = rotate i j x := by
  unfold rotate swap
  split_ifs <;> omega

end PacketMix
