module

public import StrictExchange.Encoding

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StrictExchange

theorem factor_eq (P : Type) [Fintype P] :
    factor P = 200 * (Fintype.card P + 1)^2 := by
  simp [factor, Site, Slot]
  ring

theorem factor_pos (P : Type) [Fintype P] : 0 < factor P := by
  rw [factor_eq]
  positivity

end StrictExchange
end
