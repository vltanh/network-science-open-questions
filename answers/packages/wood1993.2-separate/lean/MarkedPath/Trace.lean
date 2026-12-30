module

public import MarkedPath.Family

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkedPath
open Node

variable {V : Type}

variable {H : Core V}

def tail (l : List V) : List (Node V) := l.map O ++ [T]

private theorem slice (i : V) (l : List (Node V)) (h : Steps (link H) (O i) l T) :
    ∃ r, l = tail r ∧ Steps (aug H) i r H.d := by
  induction l generalizing i with
  | nil => simp [Steps] at h
  | cons j l ih =>
    rw [Steps] at h
    cases j <;> simp only [link,false_and] at h
    case T =>
      cases l with
      | nil => exact ⟨[],rfl,h.1⟩
      | cons j l =>
        have q := h.2
        cases j <;> simp [Steps,link] at q
    case O j =>
      obtain ⟨r,rfl,k⟩ := ih j h.2
      exact ⟨j :: r,rfl,h.1,k⟩

theorem register (H : Core V) (i : V) (l : List V) :
    Steps (link H) (O i) (tail l) T ↔ Steps (aug H) i l H.d := by
  induction l generalizing i with
  | nil => simp [Steps,tail,link]
  | cons j l ih =>
    change (aug H i j ∧ Steps (link H) (O j) (tail l) T) ↔ (aug H i j ∧ _)
    rw [ih]

theorem clean (i : V) (l : List V) :
    ((U : Node V) :: O i :: tail l).Nodup ↔ (i :: l).Nodup := by
  have inj : Function.Injective (O : V → Node V) := fun _ _ h => O.inj h
  change (U :: ((i :: l).map O ++ [T])).Nodup ↔ _
  rw [List.nodup_cons,List.nodup_append,List.nodup_map_iff inj]
  simp

theorem record (i : V) (l : List V) (h : Steps (aug H) i l H.d) :
    (∃ e ∈ used (O i) (tail l), e ∈ marks H) ↔ H.z ∈ i :: l := by
  induction l generalizing i with
  | nil =>
    have e : i = H.d := h
    subst i
    simp [tail,used,marks,H.dz.symm]
  | cons j l ih =>
    rw [Steps] at h
    have adj : i = H.z → j = H.x := by
      intro e
      subst i
      rcases h.1 with d|⟨_,d,_⟩|⟨d,_⟩
      · exact (H.out _).mp d
      · contradiction
      · exact (H.az d.symm).elim
    change (∃ e ∈ insert (O i,O j) (used (O j) (tail l)), e ∈ marks H) ↔ _
    simp only [mem_insert,or_and_right,exists_or,exists_eq_left,ih j h.2]
    have eq : (O i,O j) ∈ marks H ↔ H.z = i := by
      simp [marks]
      exact ⟨fun h => h.1.symm, fun h => ⟨h.symm,adj h.symm⟩⟩
    simp only [eq,List.mem_cons]

private theorem endMem (i : V) (l : List V) (h : Steps (aug H) i l H.d) : H.d ∈ i :: l := by
  induction l generalizing i with
  | nil => exact List.mem_cons.mpr (.inl (Eq.symm (show i = H.d from h)))
  | cons j l ih =>
    rw [Steps] at h
    exact List.mem_cons.mpr (.inr (ih _ h.2))

private theorem noAdds (i : V) (l : List V) (h : Steps (aug H) i l H.d)
    (ha : H.a ∉ i :: l) : Steps H.arc i l H.d := by
  induction l generalizing i with
  | nil => exact h
  | cons j l ih =>
    rw [Steps] at h
    have n : H.a ≠ i ∧ H.a ∉ j :: l := by simpa only [List.mem_cons,not_or] using ha
    refine ⟨?_,ih j h.2 n.2⟩
    rcases h.1 with d|⟨_,_,d⟩|⟨d,_⟩
    · exact d
    · exact (n.2 (List.mem_cons.mpr (.inl d.symm))).elim
    · exact (n.1 d.symm).elim

private theorem restore (l : List V) (h : Steps (aug H) H.a l H.d)
    (hn : (H.a :: l).Nodup) (hz : H.z ∈ l) : Steps H.arc H.a l H.d := by
  cases l with
  | nil => contradiction
  | cons j l =>
    rw [Steps] at h
    have n := List.nodup_cons.mp hn
    refine ⟨?_,noAdds j l h.2 n.1⟩
    rcases h.1 with e|⟨e,_⟩|⟨_,e⟩
    · exact e
    · contradiction
    · subst j
      cases l with
      | nil => simp [H.dz.symm] at hz
      | cons k r =>
        have w := h.2
        rw [Steps] at w
        exact ((List.nodup_cons.mp n.2).1 (endMem _ _ w.2)).elim

theorem enlarge (H : Core V) (i : V) (l : List V) (h : Steps H.arc i l H.d) :
    Steps (aug H) i l H.d := by
  induction l generalizing i with
  | nil => exact h
  | cons j l ih =>
    rw [Steps] at h
    exact ⟨Or.inl h.1,ih _ h.2⟩

private theorem throughGate (l : List (Node V)) (h : Steps (link H) U l T)
    (hn : (U :: l).Nodup) (hm : ∃ e ∈ used U l, e ∈ marks H) : Through H := by
  cases l with
  | nil => simp [Steps] at h
  | cons j l =>
    rw [Steps] at h
    cases j <;> simp only [link,false_and] at h
    case T =>
      cases l with
      | nil => simp [used,marks] at hm
      | cons i l =>
        have q := h.2
        cases i <;> simp [Steps,link] at q
    case W =>
      cases l with
      | nil => simp [Steps] at h
      | cons i l =>
        have q := h.2
        rw [Steps] at q
        cases i <;> simp only [link,false_and] at q
        case T =>
          cases l with
          | nil => simp [used,marks] at hm
          | cons i l =>
            have r := q.2
            cases i <;> simp [Steps,link] at r
    case O j =>
      have e : j = H.a := h.1
      subst j
      obtain ⟨r,rfl,k⟩ := slice H.a l h.2
      have nd := (clean _ _).mp hn
      have m : H.z ∈ H.a :: r := by
        apply (record _ _ k).mp
        obtain ⟨e,u,b⟩ := hm
        rcases mem_insert.mp u with eq|q
        · subst e; simp [marks] at b
        · exact ⟨e,q,b⟩
      have z := (List.mem_cons.mp m).resolve_left H.az.symm
      exact ⟨r,restore r k nd z,nd,z⟩

/-- A marked simple path from the gate is equivalent to the core path. See `lem:extract`. -/
theorem extract (V : Type) (H : Core V) :
    (∃ l, Steps (link H) U l T ∧ (U :: l).Nodup ∧
      ∃ e ∈ used U l, e ∈ marks H) ↔ Through H := by
  constructor
  · rintro ⟨l,h,hn,hm⟩
    exact throughGate l h hn hm
  · rintro ⟨l,h,hn,hz⟩
    have j := enlarge H _ _ h
    refine ⟨O H.a :: tail l, ⟨rfl,(register _ _ _).mpr j⟩,(clean _ _).mpr hn,?_⟩
    obtain ⟨e,x,b⟩ := (record _ _ j).mpr (List.mem_cons.mpr (.inr hz))
    exact ⟨e,mem_insert_of_mem x,b⟩

end MarkedPath
