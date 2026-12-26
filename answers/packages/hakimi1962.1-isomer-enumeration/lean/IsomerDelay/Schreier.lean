module

public import IsomerDelay.Layer
public import Mathlib.Algebra.Group.Subgroup.Lattice

public section

namespace IsomerDelay

variable {G D : Type*} [Group G] [MulAction G D]

/-- The loop labels on a Schreier graph generate the stabilizer of its root. -/
theorem orbit_loops (S : Set G) (x : D) (p : D → G)
    (root : p x = 1)
    (rep : ∀ h ∈ Subgroup.closure S, p (h • x) ∈ Subgroup.closure S ∧ p (h • x) • x = h • x)
    (u : G) :
    (u ∈ Subgroup.closure S ∧ u • x = x) ↔
    u ∈ Subgroup.closure {g : G | ∃ a ∈ S, ∃ h ∈ Subgroup.closure S,
      g = (p ((a*h) • x))⁻¹ * a * p (h • x)} := by
  let K := Subgroup.closure S
  let L := {g : G | ∃ a ∈ S, ∃ h ∈ K, g = (p ((a*h) • x))⁻¹ * a * p (h • x)}
  let B := Subgroup.closure L
  constructor
  · rintro ⟨hu,fix⟩
    have all : ∀ h ∈ K, (p ((u*h) • x))⁻¹ * u * p (h • x) ∈ B := by
      clear fix
      induction hu using Subgroup.closure_induction with
      | mem a ha =>
        intro h hh
        exact Subgroup.subset_closure (k := L) ⟨a,ha,h,hh,rfl⟩
      | one => intro h _; simp
      | mul a b ha hb ia ib =>
        intro h hh
        have eq := B.mul_mem (ia (b*h) (K.mul_mem hb hh)) (ib h hh)
        rw [mul_assoc a b h]
        convert eq using 1
        group
      | inv a ha ih =>
        intro h hh
        have inv := B.inv_mem (ih (a⁻¹*h) (K.mul_mem (K.inv_mem ha) hh))
        rw [mul_inv_cancel_left] at inv
        convert inv using 1
        group
    simpa [fix, root] using all 1 (K.one_mem)
  · intro hu
    have le : B ≤ K ⊓ MulAction.stabilizer G x := by
      apply (Subgroup.closure_le (K := K ⊓ MulAction.stabilizer G x)).mpr
      rintro g ⟨a,ha,h,hh,rfl⟩
      obtain ⟨ph,fh⟩ := rep h hh
      have ha' : a ∈ K := Subgroup.subset_closure ha
      obtain ⟨pa,fa⟩ := rep (a*h) (K.mul_mem ha' hh)
      refine ⟨K.mul_mem (K.mul_mem (K.inv_mem pa) ha') ph, ?_⟩
      change ((p ((a*h) • x))⁻¹ * a * p (h • x)) • x = x
      rw [mul_smul, mul_smul, fh, inv_smul_eq_iff,fa,mul_smul]
    exact le hu

end IsomerDelay
