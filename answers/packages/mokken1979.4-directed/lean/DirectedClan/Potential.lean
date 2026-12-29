module

public import DirectedClan.Cycle

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DirectedClan

variable {V : Type}

variable {D a : ℕ}

def toCore (w : Core D) (b : ℕ) : Label D a → ℕ
  | .inl x => min b (cyclic x w)
  | .inr (p,i) => a-1-i.val + min b (cyclic p.val.2 w)

theorem coreLaw {U : Set (Label D a)} {w : Core D} {b : ℕ} (h : Cap U w b) :
    ∀ x ∈ U, ∀ y ∈ U, Arc x y → toCore w b x ≤ toCore w b y + 1 := by
  rintro (x|⟨p,i⟩) _ (y|⟨q,j⟩) hy e
  · have := cyclic_edge e w
    simp only [toCore]; omega
  · have hb := h q ⟨j,hy⟩
    obtain ⟨rfl,hj⟩ := e
    simp only [toCore]; omega
  · obtain ⟨rfl,hi⟩ := e
    simp only [toCore]; omega
  · obtain ⟨rfl,hj⟩ := e
    simp only [toCore]; omega

theorem globalCap (w : Core D) : Cap (Set.univ : Set (Label D a)) w a :=
  fun _ _ => Nat.le_add_right _ _

def toPath (p : Port D a) (j : Fin (a-1)) : Label D a → ℕ
  | .inl x => min a (cyclic x p.val.1) + (j.val+1)
  | .inr (q,i) => if q = p then j.val-i.val
    else a-1-i.val + min a (cyclic q.val.2 p.val.1) + (j.val+1)

theorem pathLaw (p : Port D a) (j : Fin (a-1)) (U : Set (Label D a)) :
    ∀ x ∈ U, ∀ y ∈ U, Arc x y → toPath p j x ≤ toPath p j y + 1 := by
  rintro (x|⟨q,i⟩) _ (y|⟨r,k⟩) _ e
  · have := cyclic_edge e p.val.1
    simp only [toPath]; omega
  · obtain ⟨rfl,hk⟩ := e
    by_cases h : r = p
    · subst r; simp [toPath,hk]
    simp only [toPath, h, ↓reduceIte]; omega
  · obtain ⟨rfl,hi⟩ := e
    simp only [toPath]
    split <;> omega
  · obtain ⟨rfl,hk⟩ := e
    simp only [toPath]
    split <;> omega

/-- The original cycle metric and its truncation are the induced and ambient distances. See `lem:distances`. -/
theorem distances {D a : ℕ} (ha : a = D ∨ 2 ≤ a)
    (x y : Core D) (t : ℕ) :
    (Near (@Arc D a) (Base D a) (.inl x) (.inl y) t ↔ cyclic x y ≤ t) ∧
    (Near (@Arc D a) Set.univ (.inl x) (.inl y) t ↔ min a (cyclic x y) ≤ t) := by
  constructor
  · constructor
    · intro path
      have cap : Cap (Base D a) y D := fun p ⟨i,hi⟩ => (noBase p i hi).elim
      have h := path.compare (toCore y D) (coreLaw cap)
      simpa [toCore, min_eq_right (cyclic_le x y)] using h
    exact fun ht => (along x y).pad ht
  constructor
  · intro path
    have h := path.compare (toCore y a) (coreLaw (globalCap y))
    simpa [toCore] using h
  intro h
  by_cases he : cyclic x y ≤ t
  · exact ((along (a:=a) x y).liftSet (Set.subset_univ _)).pad he
  have := cyclic_le x y
  let p : Port D a := ⟨(x,y),by simp; omega⟩
  exact (corridor (by omega : 2 ≤ a) p).pad (by omega)

/-- A point on a private path has distant core vertices in each direction. See `lem:outside`. -/
theorem outside {D a : ℕ} (p : Port D a) (i : Fin (a-1)) :
    ∃ x y : Core D, ∀ t,
      (Near Arc Set.univ (.inl x) (.inr (p,i)) t → a + (i.val+1) ≤ t) ∧
      (Near Arc Set.univ (.inr (p,i)) (.inl y) t → a + (a-1-i.val) ≤ t) := by
  refine ⟨nextV p.val.1,prevV p.val.2,fun t => ?_⟩
  have hp := p.property
  have h := cyclic_le p.val.1 p.val.2
  constructor
  · intro path
    have b := path.compare (toPath p i) (pathLaw p i _)
    simpa [toPath, cyclic_next, min_eq_left (show a ≤ D by omega)] using b
  intro path
  have b := path.compare (toCore (prevV p.val.2) a) (coreLaw (globalCap _))
  simp [toCore, cyclic_prev, min_eq_left (show a ≤ D by omega)] at b
  omega

end DirectedClan
