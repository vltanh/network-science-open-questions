module

public import TuranTriples.Count

@[expose] public section

namespace TuranTriples

open Finset

def w₅ (i : ℕ) : ℕ :=
  [136,569,569,1998080,0,1786,1995104,1230,648,1230,648][i]?.getD 0

def w₆ (i : ℕ) : ℕ :=
  [358,1510,1510,9994912,4730,4734,9982286,3262,1718,3262,1718,
    10000000,10000000,10000000][i]?.getD 0

set_option maxHeartbeats 1600000 in
theorem count₅ : fast w₅ 420 pattern = 1185407999998668228734380800 := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem count₆ : fast w₆ 576 pattern = 3822059519999935585791366979584 := by
  decide +kernel

theorem four_block : Block 4 (4*4 - 64 * gain₅) := by
  let : Nonempty (Label w₅ 420) := ⟨⟨0, ⟨⟨0,by decide⟩, 0⟩⟩⟩
  refine ⟨Label w₅ 420, inferInstance, inferInstance, core, core_symm,
    core_four (by decide +kernel), ?_⟩
  have h : subtotal w₅ 14 = 4000000 := by decide +kernel
  unfold core
  rw [mass, count₅, h]
  norm_num [gain₅]

theorem five_block : Block 5 (4*5 - 8 * gain₆) := by
  let : Nonempty (Label w₆ 576) := ⟨⟨0, ⟨⟨0,by decide⟩, 0⟩⟩⟩
  refine ⟨Label w₆ 576, inferInstance, inferInstance, core, core_symm, core_five, ?_⟩
  have h : subtotal w₆ 14 = 50000000 := by decide +kernel
  unfold core
  rw [mass, count₆, h]
  norm_num [gain₆]

theorem five (n : ℕ) : Bound n 5 (1/4 - gain₅) :=
  four_block.bound n (by decide) (by norm_num [gain₅])

theorem six (n : ℕ) : Bound n 6 (4/25 - (2/5)^3 * gain₆) :=
  five_block.bound n (by decide) (by norm_num [gain₆])

end TuranTriples
