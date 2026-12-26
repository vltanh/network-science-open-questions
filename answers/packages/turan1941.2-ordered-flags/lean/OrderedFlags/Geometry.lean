module

public import OrderedFlags.Defs

@[expose] public section

namespace OrderedFlags

open Finset
open Module
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

variable [Fintype F] [Fintype V] [FiniteDimensional F V] {q D : ℕ}

scoped instance dualFintype : Fintype (Dual F V) :=
  Fintype.ofInjective (fun a : Dual F V => (a : V → F)) DFunLike.coe_injective

def faces (F : Type) [Field F] [Fintype F] [Module F V] (B : Set V) : Finset (Dual F V) :=
  univ.filter fun a => ∀ b ∈ B, a b = 1

lemma faces_card {B : Set V} (hq : Fintype.card F = q)
    (hD : finrank F V = D) (h : (faces F B).Nonempty) :
    #(faces F B) = q ^ (D - finrank F (Submodule.span F B)) := by
  obtain ⟨a,ha⟩ := h
  replace ha := (mem_filter.mp ha).2
  let W := Submodule.span F B
  let e : ↥(faces F B) ≃ ↥W.dualAnnihilator := {
    toFun := fun b => ⟨b.val - a, by
      apply (Submodule.mem_dualAnnihilator _).mpr
      have hle : W ≤ LinearMap.ker (b.val - a) := by
        apply Submodule.span_le.mpr
        intro x hx
        rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,
          (mem_filter.mp b.property).2 x hx,ha x hx,sub_self]
      exact fun _ hx => LinearMap.mem_ker.mp (hle hx)⟩
    invFun := fun b => ⟨b.val + a, by
      apply mem_filter.mpr
      refine ⟨mem_univ _,fun x hx => ?_⟩
      rw [LinearMap.add_apply,ha x hx,(Submodule.mem_dualAnnihilator _).mp
        b.property x (Submodule.subset_span hx),zero_add]⟩
    left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
    right_inv := fun x => Subtype.ext (add_sub_cancel_right _ _)
  }
  have hW := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have he : finrank F W.dualAnnihilator = D - finrank F W := by omega
  rw [← Fintype.card_coe, Fintype.card_congr e,
    Module.card_eq_pow_finrank (K := F),hq,he]

lemma faces_le (B : Set V) (hq : Fintype.card F = q) (hD : finrank F V = D) :
    #(faces F B) ≤ q ^ (D - finrank F (Submodule.span F B)) := by
  rcases (faces F B).eq_empty_or_nonempty with h|h
  · simp [h]
  exact (faces_card hq hD h).le

lemma degree_eq (hq : Fintype.card F = q) (hD : finrank F V = D) {y : V} (hy : y ≠ 0) :
    #(univ.filter (fun a : Dual F V => a y = 1)) = q ^ (D - 1) := by
  obtain ⟨a,ha⟩ := Module.Projective.exists_dual_eq_one F hy
  have h : (faces F {y}).Nonempty := ⟨a, by simp [faces, ha]⟩
  simpa [faces,finrank_span_singleton hy] using faces_card hq hD h

lemma codegree_le (hq : Fintype.card F = q) (hD : finrank F V = D)
    {y z : V} (h : y ≠ z) :
    #(univ.filter (fun a : Dual F V => a y = 1 ∧ a z = 1)) ≤ q ^ (D - 2) := by
  suffices #(faces F {y,z}) ≤ q ^ (D - 2) by simpa [faces]
  rcases (faces F {y,z}).eq_empty_or_nonempty with he|⟨a,ha⟩
  · simp [he]
  simp [faces] at ha
  have hy : y ≠ 0 := by rintro rfl; simp at ha
  have hlt : Submodule.span F {y} < Submodule.span F {y,z} := by
    refine lt_of_le_not_ge (Submodule.span_mono (by simp)) fun hle => ?_
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (hle (Submodule.subset_span (by simp : z ∈ ({y,z} : Set V))))
    have hc := ha.2
    rw [map_smul,ha.1,smul_eq_mul,mul_one] at hc
    exact h (by rw [hc,one_smul])
  have hh := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_span_singleton hy] at hh
  exact (faces_le _ hq hD).trans
    (Nat.pow_le_pow_right (hq ▸ Fintype.card_pos) (by omega))

omit [FiniteDimensional F V] in
lemma card_vector (hq : Fintype.card F = q) (hD : finrank F V = D) :
    Fintype.card V = q ^ D := by
  rw [Module.card_eq_pow_finrank (K := F),hq,hD]

omit [FiniteDimensional F V] in
lemma card_dual (hq : Fintype.card F = q) (hD : finrank F V = D) :
    Fintype.card (Dual F V) = q ^ D := by
  rw [Module.card_eq_pow_finrank (K := F),Subspace.dual_finrank_eq,hq,hD]

lemma flag_count (hq : Fintype.card F = q) (hD : finrank F V = D) :
    Fintype.card (Flag F V) = (q ^ D - 1) * q ^ (D - 1) := by
  have h : ∀ y : V, (∑ a : Dual F V, if a y = 1 then 1 else 0) =
      if y ≠ 0 then q ^ (D - 1) else 0 := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    rw [ite_eq_left hy, ← card_filter, degree_eq hq hD hy]
  unfold Flag
  rw [Fintype.card_subtype,card_filter,Fintype.sum_prod_type]
  simp_rw [h]
  rw [← sum_filter, sum_const,smul_eq_mul,filter_ne',card_erase_of_mem (mem_univ _),
    card_univ,card_vector hq hD]

end
end OrderedFlags
