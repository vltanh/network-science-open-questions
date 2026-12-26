module

public import PositiveDiameter.Unique

public section

open Finset PositiveDiameter
open scoped Classical

namespace PositiveDiameterChallenge

universe u

section
variable {V W : Type*} {G : V → V → Prop} {H : W → W → Prop} {π : V → W}
  {n d c : ℕ} {x y z : V} {P : Profile V n}

theorem exact_iff (hn : 2 ≤ n) (hl : Loopless G) :
    Exact G n ↔ Within G n ∧ ∃ P : Profile V n, P.Fits G := by
  exact PositiveDiameter.exact_iff hn hl

theorem completion (P : Profile V n) (hn : 3 ≤ n) : Exact P.permits n := by
  exact PositiveDiameter.completion P hn

theorem clean_class (hn : 3 ≤ n) (hf : P.Fits G)
    (hi : 0 < P.level x ∧ P.level x < n) (hc : P.Clean G x) :
    Twins G x y ↔ P.level y = P.level x ∧ P.Clean G y := by
  exact PositiveDiameter.clean_class hn hf hi hc

theorem within_projection (hn : 2 ≤ n) (hl : Loopless H) (hp : Projection G H π) :
    Within G n ↔ Within H n := by
  exact PositiveDiameter.within_projection hn hl hp

theorem exact_projection (hn : 3 ≤ n) (hl : Loopless H) (hp : Projection G H π) :
    Exact G n ↔ Exact H n := by
  exact PositiveDiameter.exact_projection hn hl hp

theorem twin_projection (hp : Projection G H π) :
    Twins G x y ↔ Twins H (π x) (π y) := by
  exact PositiveDiameter.twin_projection hp

theorem clone_projection (hl : Loopless G) (ht : ∃ y, G x y ∧ G y x) :
    Projection (clone G x) G (fun v => v.getD x) := by
  exact PositiveDiameter.clone_projection hl ht

variable [Fintype V]

theorem order (P : Profile V n) (hn : 1 ≤ n) :
    Fintype.card V + P.diag = n + 1 + P.extras.card := by
  exact PositiveDiameter.order P hn

theorem accounting (hn : 2 ≤ n) (hf : P.Fits G) :
    size G + (P.holes G).card + n * (n - 1) / 2 +
      (n - 2) * P.extras.card + P.gaps.card =
      Fintype.card V * (Fintype.card V - 1) + P.diag := by
  exact PositiveDiameter.accounting hn hf

theorem deficit (hn : 3 ≤ n) (hm : n < Fintype.card V) (hf : P.Fits G) :
    upper (Fintype.card V) n =
      size G + (P.holes G).card + P.gaps.card + (n - 3) * P.diag := by
  exact PositiveDiameter.deficit hn hm hf

theorem maximum_bound (hn : 3 ≤ n) (hm : n < Fintype.card V) (hl : Loopless G)
    (h : Exact G n) : size G ≤ upper (Fintype.card V) n := by
  exact PositiveDiameter.maximum_bound hn hm hl h

theorem maximum_iff (hn : 3 ≤ n) (hm : n < Fintype.card V) (hf : P.Fits G) :
    size G = upper (Fintype.card V) n ↔
      P.holes G = ∅ ∧ P.gaps = ∅ ∧ (n = 3 ∨ P.terminal ≠ P.root) := by
  exact PositiveDiameter.maximum_iff hn hm hf

theorem completed_size (P : Profile V n) (hn : 3 ≤ n) (hm : n < Fintype.card V) :
    size P.permits = upper (Fintype.card V) n ↔
      P.gaps = ∅ ∧ (n = 3 ∨ P.terminal ≠ P.root) := by
  exact PositiveDiameter.completed_size P hn hm

theorem block_incidence (P : Profile V n) (G : V → V → Prop) (x : V) :
    ((block G x).filter fun y => ¬ P.Clean G y).card ≤ (P.holes G).card := by
  exact PositiveDiameter.block_incidence P G x

theorem large_block (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + 2 ≤ (block G x).card) :
    (0 < P.level x ∧ P.level x < n) ∧ P.Clean G x ∧
      ∀ y, y ∈ block G x ↔ P.level y = P.level x ∧ P.Clean G y := by
  exact PositiveDiameter.large_block hn hf hx

theorem localized (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + P.gaps.card + 2 ≤ (block G x).card) (hy : y ∈ P.extras) :
    P.level x ≤ P.level y + 1 ∧ P.level y ≤ P.level x + 1 := by
  exact PositiveDiameter.localized hn hf hx hy

theorem at_most_two (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + P.gaps.card + 2 ≤ (block G x).card)
    (hy : (P.holes G).card + P.gaps.card + 2 ≤ (block G y).card)
    (hz : (P.holes G).card + P.gaps.card + 2 ≤ (block G z).card) :
    Twins G x y ∨ Twins G x z ∨ Twins G y z := by
  exact PositiveDiameter.at_most_two hn hf hx hy hz

theorem distinguish (hn : 3 ≤ n) (hf : P.Fits G)
    (hx : (P.holes G).card + 2 ≤ (block G x).card)
    (hy : (P.holes G).card + 2 ≤ (block G y).card)
    (hl : P.level x < P.level y) :
    (∀ v, x = v ∨ G x v → y = v ∨ G y v) ∧
      ∃ v, (y = v ∨ G y v) ∧ ¬ (x = v ∨ G x v) := by
  exact PositiveDiameter.distinguish hn hf hx hy hl

theorem capped_order (hn : 3 ≤ n) (hf : P.Fits G) (hc : 1 ≤ c)
    (hcap : ∀ x, (block G x).card ≤ c) :
    Fintype.card V + P.diag + 1 ≤ n + 2 * c + 2 * (P.holes G).card + P.gaps.card := by
  exact PositiveDiameter.capped_order hn hf hc hcap

theorem core_bound (hn : 3 ≤ n) (hm : n < Fintype.card V) (hl : Loopless G)
    (h : Exact G n) (hd : size G + d = upper (Fintype.card V) n)
    (hcap : ∀ x, (block G x).card ≤ d + 2) : Fintype.card V ≤ n + 4 * d + 3 := by
  exact PositiveDiameter.core_bound hn hm hl h hd hcap

theorem clone_size (G : V → V → Prop) (x : V) :
    size (clone G x) = size G + closedDegree G x := by
  exact PositiveDiameter.clone_size G x

theorem without_size (hl : Loopless G) (x : V) :
    without G x + closedDegree G x = size G + 2 := by
  exact PositiveDiameter.without_size hl x

theorem growth (hn : 3 ≤ n) (hm : n < Fintype.card V) (hl : Loopless G)
    (h : Exact G n) (hd : size G + d = upper (Fintype.card V) n)
    (hx : d + 2 ≤ (block G x).card) :
    Loopless (clone G x) ∧ Exact (clone G x) n ∧
      size (clone G x) + d = upper (Fintype.card (Option V)) n := by
  exact PositiveDiameter.growth hn hm hl h hd hx

theorem reduction (hn : 3 ≤ n) (hm : n < Fintype.card V) (hl : Loopless G)
    (h : Exact G n) (hd : size G + d = upper (Fintype.card V) n)
    (hx : d + 3 ≤ (block G x).card) :
    Exact (fun u v : {v // v ≠ x} => G u.val v.val) n ∧
    n < Fintype.card V - 1 ∧
    size (fun u v : {v // v ≠ x} => G u.val v.val) + d = upper (Fintype.card V - 1) n := by
  exact PositiveDiameter.reduction hn hm hl h hd hx

variable [Fintype W]

theorem expansion (hn : 3 ≤ n) (hl : Loopless G) (hh : Loopless H)
    (hm : n < Fintype.card W) (h : Exact H n) (hd : size H + d = upper (Fintype.card W) n)
    (hp : Projection G H π)
    (hc : ∀ x y, x ≠ y → π x = π y → d + 2 ≤ (block H (π x)).card) :
    Exact G n ∧ size G + d = upper (Fintype.card V) n := by
  exact PositiveDiameter.expansion hn hl hh hm h hd hp hc

variable {U : Type*} [Fintype U] {K : U → U → Prop} {σ : V → U}

omit [Fintype V] in
theorem unique_core (hl : Loopless H) (hk : Loopless K)
    (hp : Projection G H π) (hs : Projection G K σ)
    (hc : ∀ v, (block H (π v)).card = (block K (σ v)).card) :
    ∃ e : W ≃ U, ∀ a b, H a b ↔ K (e a) (e b) := by
  exact PositiveDiameter.unique_core hl hk hp hs hc

end

variable {n d : ℕ}

theorem classification {V : Type u} [Fintype V] {G : V → V → Prop} (hn : 3 ≤ n)
    (hm : n < Fintype.card V) (hl : Loopless G) :
    Exact G n ∧ size G + d = upper (Fintype.card V) n ↔
    ∃ (W : Type u) (_ : Fintype W) (H : W → W → Prop) (π : V → W),
      Projection G H π ∧ Loopless H ∧ Exact H n ∧
      n < Fintype.card W ∧ Fintype.card W ≤ n + 4*d + 3 ∧
      size H + d = upper (Fintype.card W) n ∧
      ∀ v, (block H (π v)).card = min (d + 2) (block G v).card := by
  exact PositiveDiameter.classification hn hm hl

end PositiveDiameterChallenge
