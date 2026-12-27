module

public import SwitchPaths.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SwitchPaths

variable {I X : Type} [Fintype I]

theorem nonempty_count {d : I → ℕ} (h : d ≠ 0) : ∃ i, 0 < d i := by
  by_contra! hb
  exact h (funext fun i => Nat.eq_zero_of_le_zero (hb i))

theorem single_batch {R : Side I X → Side I X → Prop} (h : Rules R)
    {a b : Side I X} (e : R a b) (ne : a.1 ≠ b.1) (pos : a.1 ≠ 0) : Batch a.1 := by
  obtain ⟨x, hx⟩ := nonempty_count pos
  refine ⟨fun i => ?_, sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, mem_univ x, hx⟩, h.budget e⟩
  by_contra! hi
  exact ne (h.twins e i hi)

/-- Possible changes in distinguished counts. See `lem:alternatives`. -/
theorem alternatives {R : Side I X → Side I X → Prop} (h : Rules R)
    {a b : Side I X} (e : R a b) :
    a.1 = b.1 ∨ (a.1 = 0 ∧ Batch b.1) ∨ (b.1 = 0 ∧ Batch a.1) := by
  by_cases ne : a.1 = b.1
  · exact .inl ne
  right
  by_cases ha : a.1 = 0
  · exact .inl ⟨ha, single_batch h (h.reverse e) (Ne.symm ne) (fun hb => ne (ha.trans hb.symm))⟩
  have da := single_batch h e ne ha
  by_cases hb : b.1 = 0
  · exact .inr ⟨hb, da⟩
  have db := single_batch h (h.reverse e) (Ne.symm ne) hb
  obtain ⟨x, hx⟩ := nonempty_count ha
  obtain ⟨y, hy⟩ := nonempty_count hb
  obtain rfl := h.meeting e x y hx hy
  refine False.elim (ne (funext fun i => ?_))
  by_cases p : 0 < a.1 i
  · have eq := h.meeting e i x p hy
    subst i
    have := da.1 x
    have := db.1 x
    omega
  · have q : ¬ 0 < b.1 i := fun q => p ((h.meeting e x i hx q) ▸ hx)
    omega

omit [Fintype I] in
theorem display_inj (X : Type) : Function.Injective (display (I := I) X) := by
  intro n m e
  exact funext (fun i => Option.some.inj (congrFun (congrArg Prod.fst e) i))

omit [Fintype I] in
theorem put_display (X : Type) (n : I → ℕ) (a : Side I X) :
    put (display X n) a = display X (n + a.1) := rfl

omit [Fintype I] in
theorem remainder {s : Stock I X} {a : Side I X} {n : I → ℕ}
    (e : display X n = put s a) : ∃ r, s = display X r ∧ n = r + a.1 := by
  have h (i : I) : ∃ c, s.1 i = some c ∧ c + a.1 i = n i :=
    Option.map_eq_some_iff.mp (congrFun (congrArg Prod.fst e.symm) i)
  choose r hr he using h
  exact ⟨r, Prod.ext (funext hr) (funext fun x =>
    Option.map_eq_none_iff.mp (congrFun (congrArg Prod.snd e.symm) x)),
    (funext he).symm⟩

theorem add_batch {R : Side I X → Side I X → Prop} (h : Rules R)
    (n : I → ℕ) {d : I → ℕ} (hd : Batch d) :
    Adj R (display X n) (display X (n + d)) := by
  obtain ⟨a, b, e, ha, hb⟩ := h.supply d hd
  refine ⟨fun eq => ?_, display X n, a, b, e, by rw [put_display, ha, add_zero],
    by rw [put_display, hb]⟩
  have he := display_inj X eq
  have zero : d = 0 := by
    funext i
    have hh := congrFun he i
    simp only [Pi.add_apply] at hh
    exact Nat.eq_zero_of_le_zero (by omega)
  have hh := hd.2.1
  simp [zero] at hh

theorem adj_symm {R : Side I X → Side I X → Prop} (h : Rules R)
    {v w : Stock I X} (e : Adj R v w) : Adj R w v := by
  obtain ⟨ne, s, a, b, r, u, f⟩ := e
  exact ⟨ne.symm, s, b, a, h.reverse r, f, u⟩

/-- Every neighbor is a displayed vector and all signed moves are possible. See `thm:coordinates`. -/
theorem coordinates {R : Side I X → Side I X → Prop} (h : Rules R)
    (n : I → ℕ) (v : Stock I X) :
    Adj R (display X n) v ↔ ∃ m, v = display X m ∧ Move n m := by
  constructor
  · rintro ⟨ne, s, a, b, r, left, rfl⟩
    obtain ⟨k, rfl, rfl⟩ := remainder left
    rw [put_display] at ne ⊢
    refine ⟨k + b.1, rfl, ?_⟩
    rcases alternatives h r with eq | ⟨za, batch⟩ | ⟨zb, batch⟩
    · exact False.elim (ne (by rw [eq]))
    · exact ⟨_, batch, .inl (by rw [za, add_zero])⟩
    · exact ⟨_, batch, .inr (by rw [zb, add_zero])⟩
  · rintro ⟨m, rfl, b, hb, eq | eq⟩
    · rw [eq]
      exact add_batch h _ hb
    · rw [eq]
      exact adj_symm h (add_batch h _ hb)

/-- One distinguished type gives the ray on the natural numbers. See `cor:ray`. -/
theorem ray {R : Side Unit X → Side Unit X → Prop} (h : Rules R)
    (n : ℕ) (v : Stock Unit X) :
    Adj R (display X (fun _ => n)) v ↔
      ∃ m : ℕ, v = display X (fun _ => m) ∧ (n + 1 = m ∨ m + 1 = n) := by
  rw [coordinates h]
  constructor
  · rintro ⟨m, rfl, b, hb, eq⟩
    have hi := hb.1 ()
    have lo := hb.2.1
    rw [Fintype.sum_unique] at lo
    change 0 < b () at lo
    refine ⟨m (), congrArg _ (funext fun i => rfl), ?_⟩
    rcases eq with e | e
    · left
      rw [e, Pi.add_apply]
      omega
    · right
      have := congrFun e ()
      simp only [Pi.add_apply] at this
      omega
  · rintro ⟨m, eq, step⟩
    refine ⟨fun _ => m, eq, fun _ => 1, ?_, ?_⟩
    · simp [Batch]
    · rcases step with e | e
      · exact .inl (funext fun _ => e.symm)
      · exact .inr (funext fun _ => e.symm)

end SwitchPaths
