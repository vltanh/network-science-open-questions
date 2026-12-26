module

public import HiddenTips.Defs

public section

namespace HiddenTips

variable {L n : ℕ} {C D : ℤ → Prop} {U : Atom L → Atom L → Prop}
  {r : ℤ} {x y : Atom L}

theorem radius_step (h : Bond C x y) (r : ℤ) : radius r y ≤ radius r x + 1 := by
  unfold radius height
  rcases h with ⟨hx, hy, he⟩ | ⟨he, ha⟩ | ⟨he, _, _, ho, _⟩ <;> omega

theorem lower (h : Arrives C U r n x) : radius r x ≤ n := by
  induction h with
  | start => simp [radius, height, base]
  | step _ edge _ ih => exact le_trans (radius_step edge r) (Nat.succ_le_succ ih)

theorem shortest (C : ℤ → Prop) (r : ℤ) (x : Atom L) :
    Arrives C (fun _ _ ↦ True) r (radius r x) x := by
  suffices ∀ m (y : Atom L), radius r y = m → Arrives C (fun _ _ ↦ True) r m y from
    this _ x rfl
  intro m
  induction m with
  | zero =>
    rintro ⟨i, j, hj⟩ hm
    simp only [radius, height] at hm
    have hi : i = r := by omega
    have hz : j = 0 := by omega
    subst i j
    exact .start
  | succ m ih =>
    rintro ⟨i, j, hj⟩ hm
    rcases hj with ⟨h₁,h₂⟩
    simp only [radius, height] at hm
    by_cases z : j = 0
    · subst j
      let k := if i < r then i + 1 else i - 1
      have hk : (k - r).natAbs = m ∧ (k - i).natAbs = 1 := by
        unfold k
        split <;> omega
      apply Arrives.step (ih (base L k) (by simp [base, radius, height, hk.1])) _ trivial
      exact Or.inl ⟨rfl, rfl, hk.2⟩
    · let k := if j < 0 then j + 1 else j - 1
      have hk : k ∈ Set.Icc (-(L : ℤ)) (L : ℤ) ∧
          (i-r).natAbs + k.natAbs = m ∧ (k-j).natAbs = 1 := by
        rw [Set.mem_Icc]
        unfold k
        split <;> omega
      apply Arrives.step (ih (i, ⟨k, hk.1⟩) hk.2.1) _ trivial
      exact Or.inr (Or.inl ⟨rfl, hk.2.2⟩)

end HiddenTips
