module

public import IsomerDelay.Loose

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

variable [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A redundant edge remains redundant after an edge in another component is removed. -/
theorem local_loose {s : V → Bool} (hs : Closed X s) (hab : s a = s b)
    (hcd : s c = s d) (hne : s a ≠ s c)
    (free : ∀ t, Closed (X + edge c d) t → t a = t b) :
    ∀ t, Closed X t → t a = t b := by
  intro t ht
  let mix v := if s v = s a then t v else t a
  have hmix : Closed (X + edge c d) mix := by
    apply closed_add.mpr
    constructor
    · intro u v hp
      simp only [mix, hs u v hp, ht u v hp]
    · apply closed_edge.mpr
      simp [mix, ← hcd, Ne.symm hne]
  simpa [mix, hab] using free mix hmix

theorem join_count {s : V → Bool} (hs : Closed X s) (hab : s a = s b)
    (hcd : s c = s d) (hne : s a ≠ s c)
    (free : ∀ t, Closed (X + edge c d) t → t a = t b) :
    (cuts (X + edge c d + edge a b)).card =
      2 * (cuts (X + edge a c + edge b d)).card := by
  have eq : cuts (X + edge a c + edge b d) =
      cuts (X + edge c d + edge a b + edge a c) := by
    ext t
    simp only [cut_mem, closed_add, closed_edge]
    constructor
    · rintro ⟨⟨h, ac⟩, bd⟩
      have ab := local_loose hs hab hcd hne free t h
      exact ⟨⟨⟨h, ac.symm.trans (ab.trans bd)⟩, ab⟩, ac⟩
    · rintro ⟨⟨⟨h, cd⟩, ab⟩, ac⟩
      exact ⟨⟨h, ac⟩, ab.symm.trans (ac.trans cd)⟩
  rw [eq]
  apply cut_half (s := s) _ hne
  simp [closed_add, closed_edge, hs, hab, hcd]

theorem far_edge {s : V → Bool} (v : Valid F) (ha : s a = s b) (ns : s c ≠ s a)
    (hm : 0 < degree (F + edge a b) c) :
    ∃ d T, c ≠ d ∧ Valid T ∧ F = T + edge c d := by
  have ac : c ≠ a := fun e => ns (congrArg _ e)
  have bc : c ≠ b := fun e => ns ((congrArg _ e).trans ha.symm)
  simp only [degree_add, edge_degree, ite_eq_right ac, ite_eq_right bc, add_zero] at hm
  obtain ⟨d, pos⟩ := exists_incident hm
  have cd := v.ne pos
  exact ⟨d, F - edge c d, cd, v.sub (edge_ok cd), (sub_add (edge_le v pos)).symm⟩

theorem merge_given (v : Valid F) (w : Valid Y) (m : mass F = mass Y)
    (touch : ∀ s, Closed X s → ∀ i j, s i ≠ s j → ∃ c, s c ≠ s i ∧ 0 < degree F c)
    (goal : Connected (X+Y)) (bad : ¬ Connected (X+F)) :
    ∃ T, Valid T ∧ degree T = degree F ∧
      (cuts (X+F)).card = 2 * (cuts (X+T)).card ∧ Small (X+F) (X+T) 4 := by
  have more : (cuts (X+Y)).card < (cuts (X+F)).card :=
    lt_of_not_ge (fun h => bad (goal.of_count h))
  obtain ⟨a, b, R, _, ok, rfl, free⟩ := loose v w m more
  unfold Connected at bad
  push Not at bad
  obtain ⟨s, hs, i, j, ne⟩ := bad
  have hab := closed_edge.mp (closed_add.mp (closed_add.mp hs).2).2
  obtain ⟨z, nz⟩ : ∃ z, s a ≠ s z := by
    by_contra! h
    exact ne ((h i).symm.trans (h j))
  obtain ⟨c, ns, hm⟩ := touch s (closed_add.mp hs).1 a z nz
  obtain ⟨e, T, _, vt, rfl⟩ := far_edge ok hab ns hm
  have hcd := closed_edge.mp (closed_add.mp (closed_add.mp (closed_add.mp hs).2).1).2
  have ac : a ≠ c := fun h => ns (congrArg _ h.symm)
  have be : b ≠ e := fun h => ns (hcd.trans ((congrArg _ h.symm).trans hab.symm))
  refine ⟨T + edge a c + edge b e, (vt.add (edge_ok ac)).add (edge_ok be), ?_, ?_, ?_⟩
  · funext u
    simp only [degree_add, edge_degree]
    ac_rfl
  · rw [← add_assoc X T] at free
    rw [← add_assoc X, ← add_assoc X, ← add_assoc X, ← add_assoc X]
    exact join_count
      (closed_add.mpr ⟨(closed_add.mp hs).1,
        (closed_add.mp (closed_add.mp (closed_add.mp hs).2).1).1⟩)
      hab hcd (Ne.symm ns) free
  · have h (A B : Graph V) (ha : mass A = 4) :
        gap (X + T + A) (X + T + B) ≤ 4 := by
      rw [← ha]
      apply gap_le
      exact fun i j => Nat.add_le_add_right (le_add (X+T) B i j) _
    unfold Small
    simpa only [add_assoc] using
      And.intro (h (edge c e + edge a b) (edge a c + edge b e) (by simp))
        (h (edge a c + edge b e) (edge c e + edge a b) (by simp))

theorem merge (v : Valid F) (w : Valid Y) (deg : degree F = degree Y)
    (goal : Connected (X+Y)) (bad : ¬ Connected (X+F)) :
    ∃ T, Valid T ∧ degree T = degree F ∧
      (cuts (X+F)).card = 2 * (cuts (X+T)).card ∧ Small (X+F) (X+T) 4 := by
  apply merge_given v w (by simp [mass, deg]) _ goal bad
  intro s hs i j ne
  obtain ⟨c, d, ns, hp⟩ := crossing goal hs ne w
  refine ⟨c, ns, ?_⟩
  rw [deg]
  exact lt_of_lt_of_le hp (single_le_sum (f := Y c) (by simp) (mem_univ d))

omit [DecidableEq V] in
theorem gap_refl (X : Graph V) : gap X X = 0 := by
  unfold gap
  rw [show X - X = 0 by funext i j; exact Nat.sub_self _, mass_zero]

/-- Each merger uses a unit switch and halves the number of closed cuts. -/
theorem repair {k : ℕ} (v : Valid F) (w : Valid Y) (deg : degree F = degree Y)
    (goal : Connected (X+Y))
    (bound : (cuts (X+F)).card ≤ 2^k * (cuts (X+Y)).card) :
    ∃ T, Valid T ∧ degree T = degree F ∧ Connected (X+T) ∧ Small (X+F) (X+T) (4*k) := by
  induction k generalizing F with
  | zero =>
    simp only [pow_zero, one_mul] at bound
    exact ⟨F, v, rfl, goal.of_count bound, by simp [Small, gap_refl]⟩
  | succ k ih =>
    by_cases ok : Connected (X+F)
    · exact ⟨F, v, rfl, ok, by simp [Small, gap_refl]⟩
    obtain ⟨U, vu, du, half, cost⟩ := merge v w deg goal ok
    rw [half, pow_succ', mul_assoc] at bound
    obtain ⟨T, vt, dt, hg, c⟩ := ih vu (du.trans deg) (by omega)
    exact ⟨T, vt, dt.trans du, hg, by rw [show 4*(k+1)=4+4*k by omega]; exact small_join cost c⟩

end IsomerDelay
