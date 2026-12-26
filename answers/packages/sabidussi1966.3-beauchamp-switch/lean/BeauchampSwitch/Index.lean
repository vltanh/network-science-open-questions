module

public import BeauchampSwitch.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace BeauchampSwitch

def beforeIndex (m : ℚ) : ℚ :=
  (16*m+75)⁻¹ + (16*m+76)⁻¹ + (4*m+19)*(24*m+115)⁻¹ +
  4*(22*m+106)⁻¹ + (4*m+16)*(30*m+145)⁻¹

def afterIndex (m : ℚ) : ℚ :=
  (16*m+74)⁻¹ + (16*m+77)⁻¹ + (24*m+113)⁻¹ + (4*m+18)*(24*m+116)⁻¹ +
  4*(22*m+105)⁻¹ + (4*m+16)*(30*m+144)⁻¹

set_option maxHeartbeats 3000000 in
theorem index_lt (m : ℚ) (hm : 0 ≤ m) : afterIndex m < beforeIndex m := by
  unfold afterIndex beforeIndex
  rw [← sub_pos]
  field_simp
  ring_nf
  positivity

end BeauchampSwitch
