module

public import FourSets.Large
public import FourSets.Upper
public import FourSets.Components

@[expose] public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H : Fam} {x y z t b m k : ℕ}

theorem lower (hy : HenningYeo) (hm : 0 < m) (hv : #V = 7*m+3)
    (hu : Uniform V E) (ht : Turan V E (4*m+3)) : 7*m+3 ≤ #E :=
  lower_from_bounds chvatal_mcdiarmid henning_lowenstein hy hm hv hu ht

theorem exact_value (hy : HenningYeo)
    (hm : 0 < m) (hv : #V = 7*m+3) : Exact m V :=
  ⟨upper hm hv,fun _ hu ht => lower hy hm hv hu ht⟩

end FourSets
