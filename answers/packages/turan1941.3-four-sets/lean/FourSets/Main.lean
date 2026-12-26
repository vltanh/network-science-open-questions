module

public import FourSets.Large
public import FourSets.Upper

@[expose] public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H : Fam} {x y z t b m k : ℕ}

theorem exact_value (cm : ChvatalMcDiarmid) (hl : HenningLowenstein) (hy : HenningYeo)
    (hm : 0 < m) (hv : #V = 7*m+3) : Exact m V :=
  ⟨upper hm hv,fun _ hu ht => lower cm hl hy hm hv hu ht⟩

end FourSets
