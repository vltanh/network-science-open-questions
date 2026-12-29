module

public import DirectedClan.Upper

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DirectedClan

variable {V : Type}

variable {D a : ℕ}

theorem cyclic_le (x y : Core D) : cyclic x y ≤ D := by
  unfold cyclic
  split <;> omega

@[simp] theorem cyclic_self (x : Core D) : cyclic x x = 0 := by simp [cyclic]

theorem cyclic_prev (x : Core D) : cyclic x (prevV x) = D := by
  have hv : (prevV x).val = if x.val = 0 then D else x.val-1 := by
    unfold prevV
    split <;> simp
  unfold cyclic
  split_ifs at * <;> omega

theorem cyclic_next (x : Core D) : cyclic (nextV x) x = D := by
  have hv : (nextV x).val = if x.val < D then x.val+1 else 0 := by
    unfold nextV
    split <;> simp
  unfold cyclic
  split_ifs at * <;> omega

theorem cyclic_edge {x y : Core D} (h : cyclic x y = 1) (z : Core D) :
    cyclic x z ≤ cyclic y z + 1 := by
  unfold cyclic at *
  split_ifs at * <;> omega

theorem reverse_sum (x y : Core D) (h : 0 < cyclic x y) :
    cyclic x y + cyclic y x = D+1 := by
  unfold cyclic at *
  split_ifs at * <;> omega

theorem last_position {x y z : Core D} (h : cyclic y x ≤ cyclic z x) :
    cyclic y (prevV z) + cyclic z x = D + cyclic y x := by
  by_cases hz : z.val = 0
  · have hep : (prevV z).val = D := by simp [prevV,hz]
    unfold cyclic at *
    split_ifs at * <;> omega
  have hep : (prevV z).val = z.val-1 := by simp [prevV,hz]
  unfold cyclic at *
  split_ifs at * <;> omega

theorem basePoint (x : Core D) : Sum.inl x ∈ Base D a := ⟨x,rfl⟩

theorem noBase (p : Port D a) (i : Fin (a-1)) : Sum.inr (p,i) ∉ Base D a := by
  simp [Base]

theorem simple (x : Label D a) : ¬ Arc x x := by
  rcases x with x|⟨p,i⟩ <;> simp [Arc]

theorem along (x y : Core D) :
    Near Arc (Base D a) (.inl x) (.inl y) (cyclic x y) := by
  suffices h : ∀ t, ∀ u : Core D, cyclic u y = t →
      Near Arc (Base D a) (.inl u) (.inl y) t from h _ x rfl
  intro t
  induction t with
  | zero =>
    intro u hu
    have he : u = y := by
      apply Fin.ext
      unfold cyclic at hu
      split at hu <;> omega
    subst u
    exact stay (basePoint _) _ _
  | succ t ih =>
    intro u hu
    have ne : (nextV u).val = if u.val < D then u.val+1 else 0 := by
      unfold nextV
      split <;> simp
    refine ⟨basePoint _,.inl (nextV u),Or.inr ?_,ih _ ?_⟩
    · change cyclic u (nextV u) = 1
      unfold cyclic at *
      split_ifs at * <;> omega
    unfold cyclic at *
    split_ifs at * <;> omega

theorem corridor (ha : 2 ≤ a) (p : Port D a) :
    Near Arc Set.univ (.inl p.val.1 : Label D a) (.inl p.val.2) a := by
  have tail : ∀ k, ∀ i : Fin (a-1), i.val + 1 + k = a →
      Near Arc Set.univ (.inr (p,i)) (.inl p.val.2) k := by
    intro k
    induction k with
    | zero => intros; omega
    | succ k ih =>
      intro i h
      by_cases hk : k = 0
      · subst k
        exact ⟨Set.mem_univ _,.inl p.val.2,Or.inr ⟨rfl,by omega⟩,stay (Set.mem_univ _) _ _⟩
      let j : Fin (a-1) := ⟨i.val+1,by omega⟩
      exact ⟨Set.mem_univ _,.inr (p,j),Or.inr ⟨rfl,rfl⟩,ih j (by simp [j]; omega)⟩
  let i : Fin (a-1) := ⟨0,by omega⟩
  have h : Near Arc Set.univ (.inl p.val.1 : Label D a) (.inl p.val.2) (a-1+1) :=
    ⟨Set.mem_univ _,.inr (p,i),Or.inr ⟨rfl,rfl⟩,tail _ i (by simp [i]; omega)⟩
  exact h.pad (by omega)

end DirectedClan
