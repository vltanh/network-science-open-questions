module

public import LateClique.RegularDisconnection
public import LateClique.NumericCertificate

@[expose] public section
open Filter Topology
noncomputable section

namespace LateClique

/-- The limiting cubic disconnection constant and a rational enclosure.
See `prop:cubic-constant`. -/
theorem cubicConstant :
    ∃ L : ℝ, Tendsto (fun j : ℕ => (j:ℝ)^4 * tailProb (fullSet 4) (fullSet 4) j)
      atTop (𝓝 L) ∧
      74310320052973 / 10^12 < regularConstant 3 L ∧ regularConstant 3 L < 74310320052978 / 10^12 ∧
      Tendsto (fun n => conditional n 3 * (Real.log n)^8) (evenOrders 3)
        (𝓝 (regularConstant 3 L)) := by
  obtain ⟨L,hL,_,hc,_⟩ := regular_disconnection 3 (by decide)
  have hm : regularConstant 3 L = 32/3 * L := by
    norm_num [regularConstant,Nat.factorial]
    ring
  obtain ⟨hl,hu⟩ := Cubic.enclosure hL
  rw [← hm] at hl hu
  exact ⟨L,hL,hl,hu,hc⟩

end LateClique
