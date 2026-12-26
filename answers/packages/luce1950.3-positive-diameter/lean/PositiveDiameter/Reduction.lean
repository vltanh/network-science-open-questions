module

public import PositiveDiameter.Growth

public section

open Finset
open scoped Classical

namespace PositiveDiameter

variable {V : Type*} [Fintype V] {G : V → V → Prop} {x : V} {n d : ℕ}

lemma erase_projection (hl : Loopless G) (hx : 3 ≤ (block G x).card) :
    ∃ π : V → {v // v ≠ x}, Projection G (fun u v => G u.val v.val) π ∧
      ∀ v, π v.val = v := by
  have ho := card_erase_of_mem (mem_block.mpr (Twins.refl G x))
  obtain ⟨y, hy, z, hz, he⟩ := one_lt_card.mp
    (show 1 < ((block G x).erase x).card by omega)
  obtain ⟨hyx, hy'⟩ := mem_erase.mp hy
  obtain ⟨hzx, hz'⟩ := mem_erase.mp hz
  let π : V → {v // v ≠ x} := fun u => if h : u = x then ⟨y, hyx⟩ else ⟨u, h⟩
  have hπ : ∀ v, Twins G v (π v).val := by
    intro v
    dsimp only [π]
    split
    · next h => subst v; exact mem_block.mp hy'
    · exact Twins.refl _ _
  refine ⟨π, ⟨?_, ?_, ?_⟩, fun v => by simp [π, v.property]⟩
  · intro v
    exact ⟨v.val, by simp [π, v.property]⟩
  · intro u v
    have ha : ((π u).val = v ∨ G (π u).val v) ↔
        ((π u).val = (π v).val ∨ G (π u).val (π v).val) := by
      simpa only [eq_comm (a := v), eq_comm (a := (π v).val)] using (hπ v).2 (π u).val
    rw [← Subtype.val_inj, ← ha, ← (hπ u).1 v]
    by_cases h : u = v
    · simp [h, hl v]
    · simp [h]
  · intro a b hne hp
    have h : (π a).val = y := by
      by_cases h : a = x
      · simp [π, h]
      by_cases h' : b = x
      · simp [hp, π, h']
      · have ha := congrArg Subtype.val hp
        simp [π, h, h'] at ha
        contradiction
    have ht := (mem_block.mp hy').symm.trans (mem_block.mp hz')
    exact ⟨⟨z, hzx⟩, by change G (π a).val z; rw [h]; exact ht.adj he,
      by change G z (π a).val; rw [h]; exact ht.symm.adj he.symm⟩

theorem induced_size (G : V → V → Prop) (x : V) :
    size (fun u v : {v // v ≠ x} => G u.val v.val) = without G x := by
  unfold size without
  apply card_bij (fun p _ => (p.1.val, p.2.val))
  · intro p hp
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_erase.mpr ⟨p.1.property, mem_univ _⟩, mem_erase.mpr ⟨p.2.property, mem_univ _⟩⟩,
      (mem_filter.mp hp).2⟩
  · intro p _ q _ he
    exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Subtype.ext (Prod.mk.inj he).2)
  · intro p hp
    obtain ⟨hh, ha⟩ := mem_filter.mp hp
    obtain ⟨hp, hq⟩ := mem_product.mp hh
    exact ⟨(⟨p.1, (mem_erase.mp hp).1⟩, ⟨p.2, (mem_erase.mp hq).1⟩),
      mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩

theorem reduction (hn : 3 ≤ n) (hm : n < Fintype.card V) (hl : Loopless G)
    (h : Exact G n) (hd : size G + d = upper (Fintype.card V) n)
    (hx : d + 3 ≤ (block G x).card) :
    Exact (fun u v : {v // v ≠ x} => G u.val v.val) n ∧
    n < Fintype.card V - 1 ∧
    size (fun u v : {v // v ≠ x} => G u.val v.val) + d = upper (Fintype.card V - 1) n := by
  obtain ⟨π, hp, _⟩ := erase_projection hl (x := x) (by omega)
  rw [induced_size]
  exact ⟨(exact_projection hn (fun u => hl u.val) hp).mp h, deletion_size hn hm hl h hd hx⟩

lemma erase_block {π : V → {v // v ≠ x}}
    (hp : Projection G (fun u v => G u.val v.val) π)
    (hπ : ∀ v, π v.val = v) (v : V) :
    (block (fun u v => G u.val v.val) (π v)).card = ((block G v).erase x).card := by
  apply card_bij (fun p _ => p.val)
  · intro p h
    refine mem_erase.mpr ⟨p.property, mem_block.mpr ((twin_projection hp).mpr ?_)⟩
    rw [hπ]
    exact mem_block.mp h
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro y hy
    obtain ⟨hy', h⟩ := mem_erase.mp hy
    refine ⟨⟨y, hy'⟩, mem_block.mpr ?_, rfl⟩
    simpa only [hπ (⟨y, hy'⟩)] using (twin_projection hp).mp (mem_block.mp h)

lemma erase_order (x : V) : Fintype.card {v // v ≠ x} = Fintype.card V - 1 := by
  simp [Ne, Fintype.card_subtype_compl]

end PositiveDiameter
