module

public import BalancedExchange.Laminar

@[expose] public section
open Finset
namespace BalancedExchange

variable {V : Type} [DecidableEq V] [Fintype V] {w : V → V → ℝ}

/-- Rooting the quartet inequalities supplies the vertex offsets and
    a nonnegative similarity. See `lem:root`. -/
theorem root (sym : ∀ u v, w u v = w v u) (four : FourPoint w) (r : V) :
    ∃ (a : V → ℝ) (h : V → V → ℝ), Similar h ∧
      ∀ u v, u ≠ v → w u v = a u + a v - h u v := by
  obtain ⟨p, _, top⟩ := univ.exists_max_image
    (fun p : V × V => w p.1 p.2 - w p.1 r - w p.2 r) ⟨(r,r), mem_univ _⟩
  let m := w p.1 p.2 - w p.1 r - w p.2 r
  let a (x : V) := if x = r then -m/2 else w x r + m/2
  let h (x y : V) := a x + a y - w x y
  have pos (x y : V) (ne : x ≠ y) : 0 ≤ h x y := by
    have lim : w x y - w x r - w y r ≤ m := top (x,y) (mem_univ _)
    unfold h a
    by_cases xr : x = r
    · subst x
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm ne), sym r y]
      linarith
    by_cases yr : y = r
    · subst y
      rw [ite_eq_right xr, ite_eq_left rfl]
      linarith
    rw [ite_eq_right xr, ite_eq_right yr]
    linarith
  have zero (x : V) (xr : x ≠ r) : h x r = 0 := by
    simp only [h, a, ite_eq_right xr, ite_true]
    ring
  have commute (x y : V) : h x y = h y x := by
    unfold h
    rw [add_comm, sym x y]
  refine ⟨a, h, ⟨commute, pos, ?_⟩, fun u v _ => by unfold h; ring⟩
  intro u v t uv ut vt
  by_cases ur : u = r
  · subst u
    exact min_le_of_left_le (by rw [commute, zero t (Ne.symm ut)]; exact pos _ _ uv)
  by_cases vr : v = r
  · subst v
    exact min_le_of_right_le (by rw [commute r t, zero t (Ne.symm vt)]; exact pos _ _ uv)
  by_cases tr : t = r
  · subst t
    exact min_le_of_left_le (by rw [zero u ut]; exact pos _ _ uv)
  have cmp := four u v t r uv ut ur vt vr tr
  simp only [h, a, ite_eq_right ur, ite_eq_right vr, ite_eq_right tr]
  rcases le_max_iff.mp cmp with b | b
  · exact min_le_of_left_le (by linarith)
  · exact min_le_of_right_le (by linarith)

/-- Every symmetric four-point cost matrix has a hierarchy representation.
    See `thm:hierarchy`. -/
theorem representation (sym : ∀ u v, w u v = w v u) (four : FourPoint w) :
    ∃ (a : V → ℝ) (L : Finset (Finset V)) (c : Finset V → ℝ),
      Hierarchy L ∧ (∀ S ∈ L, 0 ≤ c S) ∧ Represents w a L c := by
  cases isEmpty_or_nonempty V with
  | inl empty =>
    exact ⟨fun _ => 0, ∅, fun _ => 0, by simp [Hierarchy], by simp, fun x => isEmptyElim x⟩
  | inr ne =>
    obtain ⟨r⟩ := ne
    obtain ⟨a,h,hs,eq⟩ := root sym four r
    obtain ⟨L,c,lam,ok,cost⟩ := levels hs
    exact ⟨a,L,c,lam,fun S hS => (ok S hS).1,
      fun x y nxy => by rw [eq x y nxy, cost x y nxy]⟩

variable {B : Type} [DecidableEq B] [Fintype B] [Nonempty B]
  {p q : V → B} {n : ℕ} {g : B → B → ℝ}

/-- A swap bound directly from costs satisfying the four-point test.
    See `cor:quartet`. -/
theorem quartet_bound (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hp : Balanced p n) (hq : Balanced q n)
    (nn : ∀ i j, 0 ≤ g i j) (bound : Bounds w p g) :
    2 * (cut w p - cut w q) ≤ (↑(n / 2 : ℕ) : ℝ) * ∑ i, ∑ j, g i j := by
  obtain ⟨_,_,_,lam,pos,rep⟩ := representation sym four
  exact gap rep lam pos hp hq nn bound

end BalancedExchange
