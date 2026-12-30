module

public import ScoreLift.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ScoreLift


open scoped BigOperators

/-- A score preserving action of prime power order gives a congruence with the fixed count. See `lem:orbit`. -/
theorem orbit {G V : Type} [AddGroup G] [Fintype V] {p a : ℕ} [Fact p.Prime]
    (size : Nat.card G = p^a) (s : V → ℕ) (τ : G → V → V)
    (zero : ∀ x, τ 0 x = x) (comp : ∀ g h x, τ (g+h) x = τ h (τ g x))
    (preserve : ∀ g x, s (τ g x) = s x) :
    Nat.card (Fiber s) ≡ Nat.card (Fixed s τ) [MOD p] := by
  have inv : ∀ g x, τ (-g) (τ g x) = x := by
    intro g x
    rw [← comp,add_neg_cancel,zero]
  let perm (g : G) : Equiv.Perm V :=
    ⟨τ g,τ (-g),inv g,fun x => by simpa using inv (-g) x⟩
  let act (g : G) (F : Fiber s) : Fiber s := by
    refine ⟨fun x y => F.val (τ g x) (τ g y),⟨fun x => F.property.1.1 _,?_⟩,?_⟩
    · intro x y ne
      exact F.property.1.2 _ _ ((perm g).injective.ne ne)
    · funext x
      calc
        _ = wins F.val (τ g x) :=
          Fintype.sum_equiv (perm g) _ _ fun _ => rfl
        _ = s x := by rw [F.property.2,preserve]
  let : AddAction G (Fiber s) :=
    { vadd := act
      zero_vadd := fun F => by
        apply Subtype.ext
        funext x y
        change F.val (τ 0 x) (τ 0 y) = F.val x y
        rw [zero,zero]
      add_vadd := fun g h F => by
        apply Subtype.ext
        funext x y
        change F.val (τ (g+h) x) (τ (g+h) y) = F.val (τ h (τ g x)) (τ h (τ g y))
        rw [comp,comp] }
  have fixed : ∀ F : Fiber s, F ∈ AddAction.fixedPoints G (Fiber s) ↔ stable τ F.val := by
    intro F
    rw [AddAction.mem_fixedPoints]
    constructor
    · intro h g x y
      exact congrArg (fun t : Fiber s => t.val x y) (h g)
    · intro h g
      exact Subtype.ext (funext fun x => funext fun y => h g x y)
  have e := Equiv.subtypeEquivRight fixed
  have h := (IsAddPGroup.of_card size).card_modEq_card_fixedPoints (Fiber s)
  rw [show Nat.card (AddAction.fixedPoints G (Fiber s)) = Nat.card (Fixed s τ) from
    Nat.card_congr e] at h
  exact h

end ScoreLift
