module

public import MayerRatios.BreakGlue

@[expose] public section

namespace MayerRatios.Break

open Filter Topology Finset MeasureTheory MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ}

/-- The initial block contains at least one edge. -/
abbrev Plan (ι : Type) [Fintype ι] (n : ℕ) :=
  Σ k : ↥(range (n+1)), Split ι k.val

variable [Fintype ι] {n k : ℕ}

def tip (z : ι → Draw d) (p : Split ι k) : Option (Trunk p.1.val) :=
  Classical.choose (last_exists p.1.val p.2.2 z)

lemma tip_last (z : ι → Draw d) (p : Split ι k) : last p.1.val p.2.2 z (tip z p) :=
  Classical.choose_spec (last_exists p.1.val p.2.2 z)

def grade (z : ι → Draw d) (p : Split ι k) : ℕ :=
  p.2.2.level (tip z p)

lemma grade_pos (hn : Fintype.card ι = n+1) (z : ι → Draw d) (p : Plan ι n) :
    0 < grade z p.2 := by
  have hk := mem_range.mp p.1.property
  have hcard : 0 < Fintype.card (Trunk p.2.1.val) := by
    rw [trunk_card p.2.1 hn]
    exact Nat.sub_pos_of_lt hk
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hcard
  exact (p.2.2.2.depth_pos i).trans_le ((tip_last z p.2) i).1

def suitable (z : ι → Draw d) (p : Plan ι n) : Prop :=
  Irred p.2.2.2 (z ∘ Subtype.val)

def joined (z : ι → Draw d) (p : Plan ι n) : Tree ι := Graft.join z p.2

lemma first_joined (hn : Fintype.card ι = n+1) (z : ι → Draw d) (p : Plan ι n) :
    First (joined z p) z (grade z p.2) ↔ suitable z p :=
  first_glue _ _ _ _ (tip_last z p.2) (grade_pos hn z p)

lemma mem_labels (z : ι → Draw d) (p : Plan ι n) (i : ι) :
    i ∈ p.2.1.val ↔ grade z p.2 < (joined z p).depth i :=
  on_branch _ _ _ _ (tip_last z p.2) i

lemma same_size (hn : Fintype.card ι = n+1) (z : ι → Draw d) {p q : Plan ι n}
    (hp : suitable z p) (hq : suitable z q) (he : joined z p = joined z q) :
    p.1 = q.1 := by
  have h₁ := (first_joined hn z p).mpr hp
  rw [he] at h₁
  have h₂ := first_unique h₁ ((first_joined hn z q).mpr hq)
  have h₃ : p.2.1.val = q.2.1.val := by
    ext i
    rw [mem_labels z p,mem_labels z q,he,h₂]
  exact Subtype.ext (by rw [← labels_card p.2.1,← labels_card q.2.1,h₃])

lemma joined_inj (hn : Fintype.card ι = n+1) (z : ι → Draw d) :
    Set.InjOn (joined (n := n) z) {p | suitable z p} := by
  rintro ⟨k,p⟩ hp ⟨l,q⟩ hq he
  have hk : k = l := same_size hn z hp hq he
  subst l
  have : p = q := join_injective z he
  rw [this]

end
end MayerRatios.Break
