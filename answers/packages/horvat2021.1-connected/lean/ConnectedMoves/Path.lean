module

public import ConnectedMoves.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ConnectedMoves


private theorem rightward {V : Type} (L R : V → Prop) (x : V) (s t u : List V)
    (hs : s ≠ []) (hu : u ≠ [] ∨ R x) :
    Moves L R (s ++ x :: (t ++ u)) (s ++ t ++ x :: u) := by
  induction t generalizing s with
  | nil => simp only [List.nil_append, List.append_nil]; exact .stay _
  | cons y t ih =>
    have hh : t ++ u ≠ [] ∨ R x := hu.imp_left (by simp_all)
    have h₀ := Moves.exchange (left := L) (right := R) s x y (t ++ u) (.inl hs) hh
    have h₁ := ih (s ++ [y]) (by simp)
    simp only [List.append_assoc, List.singleton_append] at h₁
    simpa only [List.cons_append, List.append_assoc] using h₀.join h₁

private theorem leftward {V : Type} (L R : V → Prop) (x : V) (s t u : List V)
    (hx : L x) (hu : u ≠ []) :
    Moves L R (s ++ t ++ x :: u) (s ++ x :: (t ++ u)) := by
  induction t generalizing s with
  | nil => simp only [List.nil_append, List.append_nil]; exact .stay _
  | cons y t ih =>
    have h₀ := ih (s ++ [y])
    simp only [List.append_assoc, List.singleton_append] at h₀
    have hh : t ++ u ≠ [] := by simp [hu]
    have h₁ := Moves.exchange (left := L) (right := R) s y x (t ++ u) (.inr hx) (.inl hh)
    simpa only [List.cons_append, List.append_assoc] using h₀.join h₁

private theorem inside {V : Type} (L R : V → Prop) (s t u : List V)
    (hs : s ≠ []) (hu : u ≠ []) :
    Moves L R (s ++ t ++ u) (s ++ t.reverse ++ u) := by
  induction t generalizing u with
  | nil => exact .stay _
  | cons x t ih =>
    have h₀ := rightward L R x s t u hs (.inl hu)
    have h₁ := ih (x :: u) (by simp)
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] using h₀.join h₁

/-- Path reversal under endpoint permissions, `lem:reverse`. -/
theorem reversePath {V : Type} (L R : V → Prop) (b p c : V) (t : List V)
    (hp : L p) (hc : L c) (hb : R b) :
    Moves L R (b :: p :: (t ++ [c])) (c :: (t.reverse ++ [p,b])) := by
  have h₀ := Moves.exchange (left := L) (right := R) [] b p (t ++ [c])
    (.inr hp) (.inr hb)
  have h₁ := rightward L R b [p] (t ++ [c]) [] (by simp) (.inr hb)
  have h₂ := leftward L R c [] (p::t) [b] hc (by simp)
  have h₃ := inside L R [c] (p::t) [b] (by simp) (by simp)
  simp only [List.nil_append, List.append_nil, List.reverse_cons, List.append_assoc,
    List.cons_append] at h₀ h₁ h₂ h₃
  exact ((h₀.join h₁).join h₂).join h₃

end ConnectedMoves
