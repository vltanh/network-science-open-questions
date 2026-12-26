module

public import HiddenTips.Translation

public section

open HiddenTips

namespace HiddenTipsChallenge

variable {L n : ℕ} {C : ℤ → Prop} {U : Atom L → Atom L → Prop} {r : ℤ} {x : Atom L}

/-- No walk is shorter than the assigned radius. -/
theorem lower (h : Arrives C U r n x) : radius r x ≤ n := by
  exact HiddenTips.lower h

/-- With all bonds available the radius is attained. -/
theorem shortest (C : ℤ → Prop) (r : ℤ) (x : Atom L) :
    Arrives C (fun _ _ ↦ True) r (radius r x) x := by
  exact HiddenTips.shortest C r x

/-- Arbitrary choices of tip bonds give the same event. -/
theorem invisible (C D : ℤ → Prop) (U : Atom L → Atom L → Prop) (r : ℤ) (n : ℕ) :
    Hits C U r n ↔ Hits D U r n := by
  exact HiddenTips.invisible C D U r n

theorem finite_walks (L n : ℕ) (C : ℤ → Prop) (r : ℤ) : Finite (Walks L n C r) := by
  exact HiddenTips.finite_walks L n C r

/-- Equality under translated bond states and strict inequality of walk counts
at two bases in a single graph. -/
theorem separation (hL : 0 < L) (s : ℤ) (off : ¬C r) (on : C (r+s)) :
    (∀ (U : Atom L → Atom L → Prop) (n : ℕ), Hits C U (r+s) n ↔ Hits C (pull s U) r n) ∧
    (∀ n ≤ L, Nat.card (Walks L n C (r+s)) = Nat.card (Walks L n C r)) ∧
    Nat.card (Walks L (L+1) C (r+s)) = Nat.card (Walks L (L+1) C r) + 2 := by
  exact HiddenTips.separation hL s off on

/-- Self-avoiding walks correspond to the smallest successful open sets. -/
theorem leading {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hg : LongCycles G n) (x : V) (hk : k ≤ n) :
    Nonempty (Paths G x k ≃ Good G x k) := by
  exact HiddenTips.leading hg x hk

/-- The leading coefficients agree modulo the reduced numerator of p. -/
theorem recover {F G : ℕ → ℕ} {m n a b : ℕ} (co : Nat.Coprime a b)
    (eq : scaled F m n a b = scaled G m n a b) :
    F n ≡ G n [MOD a] ∧ (F n < a → G n < a → F n = G n) := by
  exact HiddenTips.recover co eq

/-- At p=1/2 the failure recursions coincide although layer sizes differ. -/
theorem half (c : ℤ → Bool) (r t : ℤ) (hr : c r = true) (ht : c t = false) :
    (∀ k, treeMiss (1/2) c r k = treeMiss (1/2) c t k) ∧
    secondLayer (c r) = secondLayer (c t) + 1 := by
  exact HiddenTips.half c r t hr ht

end HiddenTipsChallenge
