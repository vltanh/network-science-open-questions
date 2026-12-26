module

public import OrderedFlags.Distinct
public import OrderedFlags.Ratio

@[expose] public section

namespace OrderedFlags

open Finset
open Module
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype F] [Fintype V] [FiniteDimensional F V] {q D : ℕ}

private abbrev LineFlags (F : Type) [Field F] [Module F V] (v : V) :=
  {p : F × Dual F V // p.1 ≠ 0 ∧ p.2 (p.1 • v) = 1}

private def asFlag (v : V) (x : LineFlags F v) : Flag F V :=
  ⟨(x.val.1 • v,x.val.2),x.property.2⟩

omit [Fintype F] [Fintype V] [FiniteDimensional F V] in
private lemma asFlag_injective {v : V} (hv : v ≠ 0) : Function.Injective (asFlag (F := F) v) := by
  intro x y h
  have he : x.val.1 • v = y.val.1 • v := congrArg (fun p => p.val.1) h
  exact Subtype.ext (Prod.ext ((smul_left_injective F hv) he) (congrArg (fun p => p.val.2) h))

omit [Fintype F] [Fintype V] [FiniteDimensional F V] in
private lemma no_arc (v : V) (x y : LineFlags F v) : ¬Arc (asFlag v x) (asFlag v y) := by
  rintro ⟨h,hn⟩
  have h₁ := x.property.2
  change x.val.2 (y.val.1 • v) = 1 at h
  rw [map_smul,smul_eq_mul] at h h₁
  have hx : x.val.2 v ≠ 0 := by intro hz; simp [hz] at h₁
  have he : x.val.1 = y.val.1 := mul_right_cancel₀ hx (h₁.trans h.symm)
  apply hn
  change y.val.2 (x.val.1 • v) = 1
  rw [he,y.property.2]

private lemma line_count (hq : Fintype.card F = q) (hD : finrank F V = D)
    (v : V) (hv : v ≠ 0) :
    Fintype.card (LineFlags F v) = (q-1) * q^(D-1) := by
  let P (c : F) (a : Dual F V) := c ≠ 0 ∧ a (c • v) = 1
  have h (c : F) : (∑ a, if P c a then 1 else 0) =
      if c ≠ 0 then q ^ (D - 1) else 0 := by
    rw [← card_filter]
    by_cases hc : c = 0
    · simp [P,hc]
    simpa [P,hc] using degree_eq hq hD (smul_ne_zero hc hv)
  unfold LineFlags
  rw [Fintype.card_subtype,card_filter,Fintype.sum_prod_type]
  change (∑ c, ∑ a, if P c a then 1 else 0) = _
  simp_rw [h]
  rw [← sum_filter,sum_const,smul_eq_mul,filter_ne',card_erase_of_mem (mem_univ _),
    card_univ,hq]

theorem line_bound {n : ℕ}
    (hq : Fintype.card F = q) (hD : finrank F V = D) (hD2 : 2 ≤ D)
    (f : Fin n → Flag F V) (hf : Function.Surjective f) :
    ¬(flagGraph f).IndepSetFree ((q - 1) * q ^ (D - 1)) := by
  have : Nontrivial V := Module.finrank_pos_iff.mp (show 0 < finrank F V by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let g := Function.surjInv hf ∘ asFlag (F := F) v
  have hi : Function.Injective g := (Function.injective_surjInv hf).comp (asFlag_injective hv)
  have hh (x : LineFlags F v) : f (g x) = asFlag v x := Function.rightInverse_surjInv hf _
  intro h
  apply h (univ.image g)
  refine ⟨?_,by rw [card_image_of_injective _ hi, card_univ,line_count hq hD _ hv]⟩
  intro i hi j hj _ he
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,rfl⟩ := mem_image.mp hj
  rcases he with ⟨_,hxy⟩|⟨_,hyx⟩
  · rw [hh,hh] at hxy
    exact no_arc v x y hxy
  · rw [hh,hh] at hyx
    exact no_arc v y x hyx

end
end OrderedFlags
