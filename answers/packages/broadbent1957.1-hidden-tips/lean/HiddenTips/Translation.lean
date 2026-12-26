module

public import HiddenTips.Paths
public import HiddenTips.Radius
public import HiddenTips.Digit

public section

namespace HiddenTips

variable {L n : ℕ} {C D : ℤ → Prop} {U : Atom L → Atom L → Prop}
  {r : ℤ} {x y : Atom L}

private theorem bond_shift (s : ℤ) :
    Bond C (shift s x) (shift s y) ↔ Bond (fun i ↦ C (i+s)) x y := by
  simp [Bond, Spine, Arm, Tip, height, shift, Prod.ext_iff]

private theorem rad_shift (s : ℤ) :
    radius (r+s) (shift s x) = radius r x := by simp [radius, height, shift]

private theorem lift_visit (s : ℤ)
    (h : Arrives (fun i ↦ C (i+s)) (pull s U) r n x) :
    Arrives C U (r+s) n (shift s x) := by
  induction h with
  | start => exact .start
  | step _ b u ih => exact ih.step ((bond_shift s).mpr b) u

private theorem lower_visit (s : ℤ) (h : Arrives C U (r+s) n x) :
    Arrives (fun i ↦ C (i+s)) (pull s U) r n ((shift s).symm x) := by
  induction h with
  | start =>
    rw [show (shift s).symm (base L (r+s)) = base L r by simp [shift, base]]
    exact .start
  | step _ b u ih =>
    apply ih.step
    · rw [← bond_shift s]
      simpa using b
    · simpa [pull] using u

private theorem translate (s : ℤ) :
    Hits C U (r+s) n ↔ Hits (fun i ↦ C (i+s)) (pull s U) r n := by
  constructor
  · rintro ⟨k, v, hv, hvn⟩
    refine ⟨_, _, lower_visit s hv, ?_⟩
    rw [← rad_shift s, Equiv.apply_symm_apply, hvn]
  · rintro ⟨k, v, hv, hvn⟩
    exact ⟨_, _, lift_visit s hv, (rad_shift s).trans hvn⟩

private def same_walks (s : ℤ) :
    Walks L n (fun i ↦ C (i+s)) r ≃ Walks L n C (r+s) := by
  apply Equiv.subtypeEquiv ((Equiv.refl _).arrowCongr (shift s))
  intro f
  change Simple _ r f ↔ Simple C (r+s) (shift s ∘ f)
  have h₀ : base L (r+s) = shift s (base L r) := rfl
  unfold Simple
  simp only [Function.comp_apply, h₀, Equiv.apply_eq_iff_eq, bond_shift]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h ↦ (shift s).injective.comp h, Function.Injective.of_comp⟩

theorem separation (hL : 0 < L) (s : ℤ) (off : ¬C r) (on : C (r+s)) :
    (∀ (U : Atom L → Atom L → Prop) (n : ℕ), Hits C U (r+s) n ↔ Hits C (pull s U) r n) ∧
    Nat.card (Walks L (L+1) C r) < Nat.card (Walks L (L+1) C (r+s)) := by
  refine ⟨fun U n ↦ (translate s).trans (invisible _ _ _ _ _), ?_⟩
  let D := fun i ↦ C (i+s)
  let _ := finite_walks L (L+1) C r
  let _ := finite_walks L (L+1) D r
  let _ := Fintype.ofFinite (Walks L (L+1) C r)
  let _ := Fintype.ofFinite (Walks L (L+1) D r)
  rw [← Nat.card_congr (same_walks s), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact more_walks (D := D) hL off on

end HiddenTips
