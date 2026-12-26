module

public import UnlabelledBlocks.Defs

/-! Burnside averaging on a closed finite family. A class is represented by its full orbit. -/

@[expose] public section

namespace UnlabelledBlocks

open Finset
open scoped BigOperators Classical Pointwise

noncomputable section

variable {G A : Type} [Group G] [Fintype G] [DecidableEq A] [MulAction G A]

theorem mem_copies {x y : A} : x ∈ copies G y ↔ x ∈ MulAction.orbit G y := by
  simp only [copies, mem_image, mem_univ, true_and, MulAction.mem_orbit_iff]

theorem self_mem_copies (G : Type) [Group G] [Fintype G] [MulAction G A]
    (x : A) : x ∈ copies G x :=
  mem_copies.mpr (MulAction.mem_orbit_self _)

theorem copies_eq {x y : A} : copies G x = copies G y ↔ x ∈ copies G y := by
  refine ⟨fun h => h ▸ self_mem_copies G x, fun h => ?_⟩
  have e := MulAction.orbit_eq_iff.mpr (mem_copies.mp h)
  ext z
  rw [mem_copies, mem_copies, e]

private theorem orbit_stabilizer (G : Type) [Group G] [Fintype G] [MulAction G A]
    (x : A) : #(copies G x) * #{g : G | g • x = x} = Fintype.card G := by
  let _ : Fintype (MulAction.orbit G x) :=
    Fintype.ofFinset (copies G x) fun _ => mem_copies
  have ho : Fintype.card (MulAction.orbit G x) = #(copies G x) :=
    Fintype.card_ofFinset _ _
  have hs : Fintype.card (MulAction.stabilizer G x) = #{g : G | g • x = x} :=
    Fintype.card_subtype (fun g : G => g • x = x)
  rw [← ho, ← hs]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x

private theorem stabilizers_on_orbit (G : Type) [Group G] [Fintype G] [MulAction G A]
    (x : A) :
    ∑ y ∈ copies G x, #{g : G | g • y = y} = Fintype.card G := by
  have h : 0 < #(copies G x) := card_pos.mpr ⟨x, self_mem_copies G x⟩
  calc
    _ = ∑ _y ∈ copies G x, #{g : G | g • x = x} := by
      refine sum_congr rfl fun y hy => Nat.eq_of_mul_eq_mul_left h ?_
      rw [orbit_stabilizer, ← copies_eq.mpr hy, orbit_stabilizer]
    _ = _ := by rw [sum_const, smul_eq_mul, orbit_stabilizer]

/-- The number of classes times the group order is the sum of fixed counts. -/
theorem orbit_average (G : Type) [Group G] [Fintype G] [MulAction G A]
    (X : Finset A) (hX : ∀ g : G, ∀ x ∈ X, g • x ∈ X) :
    #(X.image (copies G)) * Fintype.card G =
      ∑ g : G, #{x ∈ X | g • x = x} := by
  calc
    _ = ∑ _O ∈ X.image (copies G), Fintype.card G := by rw [sum_const, smul_eq_mul]
    _ = ∑ O ∈ X.image (copies G),
        ∑ y ∈ X with copies G y = O, #{g : G | g • y = y} := by
      refine sum_congr rfl ?_
      intro O hO
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hO
      have hf : {y ∈ X | copies G y = copies G x} = copies G x := by
        ext y
        rw [mem_filter, copies_eq, and_iff_right_iff_imp]
        intro hy
        obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (mem_copies.mp hy)
        exact hX g x hx
      rw [hf, stabilizers_on_orbit]
    _ = ∑ y ∈ X, #{g : G | g • y = y} :=
      sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem _ hx) _
    _ = _ := by
      simpa only [sum_boole, Nat.cast_id] using
        (sum_comm (s := X) (t := (univ : Finset G))
          (f := fun y g => if g • y = y then (1 : ℕ) else 0))

end

end UnlabelledBlocks
