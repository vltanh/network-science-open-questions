module

public import PrefixTransport.Dominance

@[expose] public section
open Finset
noncomputable section

namespace PrefixTransport

theorem Recurrence.row_bound {P : Problem} {F : Table} (hx : Recurrence P F)
    {i j : ℕ} (hi : i < P.m) (hj : j < P.n) :
    F (i + 1) (j + 1) ≤ F i (j + 1) + P.a i :=
  (hx.2.2 i hi j hj).le.trans (min_le_left _ _)

theorem Recurrence.col_bound {P : Problem} {F : Table} (hx : Recurrence P F)
    {i j : ℕ} (hi : i < P.m) (hj : j < P.n) :
    F (i + 1) (j + 1) ≤ F (i + 1) j + P.b j :=
  (hx.2.2 i hi j hj).le.trans ((min_le_right _ _).trans (min_le_left _ _))

theorem Recurrence.cap_bound {P : Problem} {F : Table} (hx : Recurrence P F)
    {i j : ℕ} (hi : i < P.m) (hj : j < P.n) :
    F (i + 1) (j + 1) ≤ F (P.g i) (j + 1) + P.cap i j :=
  (hx.2.2 i hi j hj).le.trans ((min_le_right _ _).trans (min_le_right _ _))

/-- Slide a corner towards the group boundary until its cap is tight. -/
private theorem corner {P : Problem} {F : Table} (hx : Recurrence P F)
    (hc : Regular P) {i j : ℕ} (hi : i < P.m) (hj : j < P.n)
    (r s : ℕ) (hg : P.g i ≤ r) (hr : r ≤ i) (hs : s ≤ j) :
    F r (j + 1) + F (i + 1) s - F r s ≤ F (P.g i) (j + 1) + P.cap i j := by
  by_cases h : r = P.g i
  · subst r
    cases s with
    | zero =>
      rw [hx.2.1, hx.2.1]
      linarith only [hc.1 i hi j hj]
    | succ s =>
      linarith only [hx.cap_bound hi (show s < P.n by omega),
        hc.2.1 i hi i (P.first i) le_rfl j hj s (by omega)]
  cases r with
  | zero => omega
  | succ r =>
    have hrg : P.g i ≤ r := by omega
    have he := P.same i hi r hrg (by omega)
    have hup := hx.cap_bound (show r < P.m by omega) hj
    rw [he] at hup
    cases s with
    | zero =>
      rw [hx.2.1, hx.2.1]
      linarith only [hup, hc.2.1 i hi r hrg (by omega) j hj j le_rfl]
    | succ s =>
      have hrm : r < P.m := by omega
      have hsn : s < P.n := by omega
      have eq := hx.2.2 r hrm s hsn
      rcases min_choice (F r (s + 1) + P.a r)
          (min (F (r + 1) s + P.b s) (F (P.g r) (s + 1) + P.cap r s)) with hm | hm
      · rw [hm] at eq
        linarith only [eq, hx.row_bound hrm hj, corner hx hc hi hj r (s + 1) hrg (by omega) hs]
      rw [hm] at eq
      rcases min_choice (F (r + 1) s + P.b s) (F (P.g r) (s + 1) + P.cap r s) with hk | hk
      · rw [hk] at eq
        linarith only [eq, hx.col_bound hi hsn, corner hx hc hi hj (r + 1) s hg hr (by omega)]
      rw [hk, he] at eq
      linarith only [eq, hup, hx.cap_bound hi hsn, hc.2.2 i hi r hrg hr j hj s hs]
termination_by r + s
decreasing_by all_goals omega

/-- The corner inequality guarantees nonnegative entries in the greedy output. See `thm:corner`. -/
theorem nonnegative (P : Problem) (x : Table) (hx : Greedy P x)
    (ha : Supplies P) (hc : Regular P) : Nonnegative P x := by
  have hg := ((cumulative P).2 x).mp hx
  intro i hi j hj
  have hr : total x (i + 1) j ≤ total x i j + P.a i := by
    cases j with
    | zero => simpa using ha.1 i hi
    | succ j => exact hg.row_bound hi (by omega)
  have hs : total x i (j + 1) ≤ total x i j + P.b j := by
    cases i with
    | zero => simpa using ha.2 j hj
    | succ i => exact hg.col_bound (by omega) hj
  have hh : total x i (j + 1) + total x (i + 1) j - total x i j ≤
      total x (i + 1) (j + 1) := by
    rw [hg.2.2 i hi j hj]
    exact le_min (by linarith only [hr]) (le_min (by linarith only [hs])
      (corner hg hc hi hj i j (P.first i) le_rfl le_rfl))
  linarith only [hh, total_cell x i j]

end PrefixTransport
