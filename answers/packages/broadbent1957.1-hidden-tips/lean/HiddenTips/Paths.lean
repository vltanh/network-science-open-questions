module

public import HiddenTips.Distance
public import Mathlib.Data.Fintype.Prod

public section

namespace HiddenTips

variable {L n : ℕ} {C D : ℤ → Prop} {U : Atom L → Atom L → Prop}
  {r : ℤ} {x y : Atom L}

private theorem bound {f : Route L n} (h : Simple C r f) (i : Fin (n+1)) :
    radius r (f i) ≤ i.val := by
  induction i using Fin.induction with
  | zero => simp [h.1, radius, base, height]
  | succ i ih => exact le_trans (radius_step (h.2.2 i) r) (Nat.succ_le_succ ih)

theorem finite_walks (L n : ℕ) (C : ℤ → Prop) (r : ℤ) : Finite (Walks L n C r) := by
  let encode : Walks L n C r → Fin (n+1) →
      Set.Icc (r - n : ℤ) (r + n) × Set.Icc (-(L : ℤ)) (L : ℤ) :=
    fun f i ↦ (⟨(f.val i).1, by
      have h := bound f.property i
      unfold radius at h
      constructor <;> omega⟩, (f.val i).2)
  apply Finite.of_injective encode
  intro f g h
  apply Subtype.ext
  funext i
  have e := congrFun h i
  exact Prod.ext (congrArg (fun a ↦ a.1.val) e) (Prod.mk.inj e).2

private theorem bare {f : Route L (L+1)} (h : Simple C r f) (off : ¬C r) (D : ℤ → Prop) :
    Simple D r f := by
  refine ⟨h.1, h.2.1, fun i ↦ ?_⟩
  rcases h.2.2 i with s | e | e
  · exact Or.inl s
  · exact Or.inr (Or.inl e)
  · have hb := bound h i.castSucc
    simp only [radius, e.2.2.1, Fin.val_castSucc] at hb
    have hi : (f i.castSucc).1 = r := by omega
    exact False.elim (off (hi ▸ e.2.1))

/-- Go up the positive arm and cross to the negative tip. -/
private def over (L : ℕ) (r : ℤ) : Route L (L+1) := fun i ↦
  (r, ⟨if i.val ≤ L then (i.val : ℤ) else -(L : ℤ), by
    constructor <;> split <;> omega⟩)

private theorem over_simple (hL : 0 < L) (on : D r) : Simple D r (over L r) := by
  refine ⟨by simp [over, base], ?_, ?_⟩
  · intro i j h
    have he := congrArg (fun v : Atom L ↦ v.2.val) h
    simp only [over] at he
    apply Fin.ext
    split_ifs at he <;> omega
  · intro i
    by_cases hi : i.val < L
    · right
      left
      refine ⟨rfl, ?_⟩
      simp only [over, Fin.val_castSucc, Fin.val_succ, ite_eq_left (le_of_lt hi)]
      omega
    · right
      right
      refine ⟨rfl, on, ?_, ?_, ?_⟩
      · simp [height, over, show i.val = L by omega]
      · simp only [over, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
      · intro e
        have he := congrArg (fun v : Atom L ↦ v.2.val) e
        simp only [over, Fin.val_castSucc, Fin.val_succ] at he
        split_ifs at he <;> omega

private theorem over_blocked (hL : 0 < L) (off : ¬C r) : ¬Simple C r (over L r) := by
  intro h
  have he := h.2.2 (Fin.last L)
  simp [Bond, Spine, Arm, Tip, over, off] at he
  omega

theorem more_walks (hL : 0 < L) (off : ¬C r) (on : D r)
    [Fintype (Walks L (L+1) C r)] [Fintype (Walks L (L+1) D r)] :
    Fintype.card (Walks L (L+1) C r) < Fintype.card (Walks L (L+1) D r) := by
  let g : Walks L (L+1) C r → Walks L (L+1) D r :=
    fun f ↦ ⟨f.val, bare f.property off D⟩
  apply Fintype.card_lt_of_injective_not_surjective g
  · exact fun _ _ h ↦ Subtype.ext (congrArg (fun v : Walks L (L+1) D r ↦ v.val) h)
  · intro hg
    obtain ⟨f,h⟩ := hg ⟨over L r, over_simple hL on⟩
    have eq : f.val = over L r := congrArg Subtype.val h
    exact over_blocked hL off (eq ▸ f.property)

end HiddenTips
