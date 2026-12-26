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

private def side (d : Bool) (z : ℤ) := if d then z else -z

/-- Go up the selected arm and cross to the opposite tip. -/
private def over (L : ℕ) (r : ℤ) (d : Bool) : Route L (L+1) := fun i ↦
  (r, ⟨side d (if i.val ≤ L then (i.val : ℤ) else -(L : ℤ)), by
    unfold side
    constructor <;> split_ifs <;> omega⟩)

private theorem over_simple (hL : 0 < L) (on : D r) (d : Bool) :
    Simple D r (over L r d) := by
  refine ⟨by simp [over, base, side], ?_, ?_⟩
  · intro i j h
    have he := congrArg (fun v : Atom L ↦ v.2.val) h
    simp only [over, side] at he
    apply Fin.ext
    split_ifs at he <;> omega
  · intro i
    by_cases hi : i.val < L
    · right
      left
      refine ⟨rfl, ?_⟩
      simp only [over, side, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    · right
      right
      refine ⟨rfl, on, ?_, ?_, ?_⟩
      · cases d <;> simp [height, over, side, show i.val = L by omega]
      · simp only [over, side, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
      · intro e
        have he := congrArg (fun v : Atom L ↦ v.2.val) e
        simp only [over, side, Fin.val_castSucc, Fin.val_succ] at he
        split_ifs at he <;> omega

private theorem over_blocked (hL : 0 < L) (off : ¬C r) (d : Bool) :
    ¬Simple C r (over L r d) := by
  intro h
  have he := h.2.2 (Fin.last L)
  cases d <;> simp [Bond, Spine, Arm, Tip, over, off, side] at he <;> omega

private def straight (f : Route L (L+1)) (r : ℤ) (d : Bool) (i : Fin (L+1)) :=
  (f i.castSucc).1 = r ∧ (f i.castSucc).2.val = side d i.val

private theorem ramp {f : Route L (L+1)} (h : Simple D r f) (d : Bool) (i : Fin (L+1))
    (hi : straight f r d i) : ∀ j ≤ i, straight f r d j := by
  induction i using Fin.induction with
  | zero =>
    intro j hj
    rwa [le_antisymm hj (Fin.zero_le j)]
  | succ i ih =>
    intro j hj
    by_cases e : j = i.succ
    · rwa [e]
    have hprev : straight f r d i.castSucc := by
      have hpre := bound h i.castSucc.castSucc
      simp only [straight, Fin.castSucc_succ, Fin.val_succ, Fin.val_castSucc, side] at hi ⊢
      simp only [radius, height, Fin.val_castSucc] at hpre
      rcases h.2.2 i.castSucc with ⟨_, hz, _⟩ | ⟨hc, ha⟩ | ⟨_, _, hh, _, _⟩
      · split_ifs at hi <;> omega
      · split_ifs at hi ⊢ <;> omega
      · unfold height at hh
        omega
    exact ih hprev j (by have := Fin.val_succ i; have := Fin.val_castSucc i; omega)

private theorem last_crossing {f : Route L (L+1)} (h : Simple D r f) (i : Fin (L+1))
    (e : Tip D (f i.castSucc) (f i.succ)) : ∃ d, f = over L r d := by
  have hb := bound h i.castSucc
  simp only [radius, e.2.2.1, Fin.val_castSucc] at hb
  have ei : i = Fin.last L := by ext; simp; omega
  subst i
  have hrow := e.2.2.1
  unfold height at hrow
  let d := decide (0 ≤ (f (Fin.last L).castSucc).2.val)
  have ht : straight f r d (Fin.last L) := by
    simp only [straight, side, d, decide_eq_true_eq, Fin.val_last] at *
    split <;> omega
  refine ⟨d, ?_⟩
  funext j
  cases j using Fin.lastCases with
  | last =>
    have hc := e.1
    have hv := e.2.2.2.1
    rw [Fin.succ_last] at hc hv
    have ha := ht.2
    simp only [Fin.val_last, side] at ha
    apply Prod.ext (hc.symm.trans ht.1)
    apply Subtype.ext
    simp only [over, side, Fin.val_last]
    split_ifs at ha ⊢ <;> omega
  | cast j =>
    have hj := ramp h d (Fin.last L) ht j (Fin.le_last j)
    apply Prod.ext hj.1
    apply Subtype.ext
    simp only [over, Fin.val_castSucc, ite_eq_left (show j.val ≤ L by omega)]
    exact hj.2

private theorem short {f : Route L n} (h : Simple C r f) (hn : n ≤ L) (D : ℤ → Prop) :
    Simple D r f := by
  refine ⟨h.1, h.2.1, fun i ↦ ?_⟩
  rcases h.2.2 i with s | e | e
  · exact Or.inl s
  · exact Or.inr (Or.inl e)
  · have hb := bound h i.castSucc
    simp only [radius, e.2.2.1, Fin.val_castSucc] at hb
    omega

theorem short_count (C D : ℤ → Prop) (r : ℤ) (hn : n ≤ L) :
    Nat.card (Walks L n C r) = Nat.card (Walks L n D r) :=
  Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _)
    fun _ ↦ ⟨fun h ↦ short h hn D, fun h ↦ short h hn C⟩)

theorem extra (hL : 0 < L) (off : ¬C r) (on : D r) :
    Nat.card (Walks L (L+1) D r) = Nat.card (Walks L (L+1) C r) + 2 := by
  let g : Walks L (L+1) C r ⊕ Bool → Walks L (L+1) D r
    | .inl f => ⟨f.val, bare f.property off D⟩
    | .inr d => ⟨over L r d, over_simple hL on d⟩
  have hi : Function.Injective g := by
    rintro (f | d) (f' | d') eq
    · exact congrArg Sum.inl (Subtype.ext
        (congrArg (fun t : Walks L (L+1) D r ↦ t.val) eq))
    · have h : f.val = over L r d' := congrArg Subtype.val eq
      exact False.elim (over_blocked hL off d' (h ▸ f.property))
    · have h : f'.val = over L r d := congrArg Subtype.val eq.symm
      exact False.elim (over_blocked hL off d (h ▸ f'.property))
    · have h := congrArg (fun t : Walks L (L+1) D r ↦
          (t.val (Fin.last (L+1))).2.val) eq
      cases d <;> cases d' <;> simp [g, over, side] at * <;> omega
  have hs : Function.Surjective g := by
    rintro ⟨f, hf⟩
    by_cases h : ∃ i : Fin (L+1), Tip D (f i.castSucc) (f i.succ)
    · obtain ⟨i, e⟩ := h
      obtain ⟨d,rfl⟩ := last_crossing hf i e
      exact ⟨.inr d, rfl⟩
    · have hh : Simple C r f := by
        refine ⟨hf.1, hf.2.1, fun i ↦ ?_⟩
        rcases hf.2.2 i with s | e | e
        · exact Or.inl s
        · exact Or.inr (Or.inl e)
        · exact False.elim (h ⟨i,e⟩)
      exact ⟨.inl ⟨f, hh⟩, rfl⟩
  let _ := finite_walks L (L+1) C r
  rw [← Nat.card_congr (Equiv.ofBijective g ⟨hi,hs⟩), Nat.card_sum, Nat.card_eq_fintype_card
      (α := Bool), Fintype.card_bool]

end HiddenTips
