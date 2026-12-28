module

public import ClanBounds.Thresholds

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ClanBounds

variable {V : Type}

variable {m n : ℕ}

abbrev Index (n : ℕ) := Fin (n-1)

def smooth (f : Word m → ℕ) :=
  ∀ a b, hammingDist a b = 1 → f a ≤ f b + 1

def fits (U : Set (Label m n)) (f : Word m → ℕ) :=
  ∀ p, Full U p → f p.1 ≤ f p.2 + n ∧ f p.2 ≤ f p.1 + n

def leftSide (U : Set (Label m n)) (p : Pair m) (i : Index n) :=
  ∀ j : Index n, j.val ≤ i.val → Sum.inr (p,j) ∈ U

def height (U : Set (Label m n)) (f : Word m → ℕ) (dip : Pair m → Prop)
    (p : Pair m) (i : Index n) : ℕ :=
  if Full U p then
    if dip p then max (f p.1 - (i.val+1)) (f p.2 - (n-(i.val+1)))
    else min (f p.1 + (i.val+1)) (f p.2 + (n-(i.val+1)))
  else if leftSide U p i then f p.1 + (i.val+1)
    else f p.2 + (n-(i.val+1))

def raise (U : Set (Label m n)) (f : Word m → ℕ) (dip : Pair m → Prop) :
    Label m n → ℕ
  | .inl a => f a
  | .inr (p,i) => height U f dip p i

theorem left_step {U : Set (Label m n)} {p : Pair m} {i j : Index n}
    (h : i.val+1 = j.val) (hj : Sum.inr (p,j) ∈ U) :
    leftSide U p i ↔ leftSide U p j := by
  constructor
  · intro hi a ha
    by_cases h' : a.val ≤ i.val
    · exact hi a h'
    · have : a = j := Fin.ext (by omega)
      exact this.symm ▸ hj
  · intro h' a ha
    exact h' a (by omega)

theorem height_step {U : Set (Label m n)} {p : Pair m} {i j : Index n}
    (f : Word m → ℕ) (dip : Pair m → Prop)
    (hi : Sum.inr (p,i) ∈ U) (hj : Sum.inr (p,j) ∈ U)
    (e : i.val+1 = j.val ∨ j.val+1 = i.val) :
    height U f dip p i ≤ height U f dip p j + 1 := by
  have h : leftSide U p i ↔ leftSide U p j := by
    rcases e with he | he
    · exact left_step he hj
    · exact (left_step he hi).symm
  simp only [height, h]
  split_ifs <;> omega

theorem height_end {U : Set (Label m n)} {p : Pair m} {i : Index n} {a : Word m}
    {f : Word m → ℕ} (hf : fits U f) (dip : Pair m → Prop)
    (hi : Sum.inr (p,i) ∈ U) (e : Link a p i) :
    f a ≤ height U f dip p i + 1 ∧ height U f dip p i ≤ f a + 1 := by
  unfold height
  by_cases h : Full U p
  · obtain ⟨h₁,h₂⟩ := hf p h
    rw [ite_eq_left h]
    rcases e with ⟨ha,rfl⟩ | ⟨ha,rfl⟩ <;> split <;> omega
  · rw [ite_eq_right h]
    rcases e with ⟨ha,rfl⟩ | ⟨ha,rfl⟩
    · have hl : leftSide U p i := by
        intro j hj
        have : j = i := Fin.ext (by omega)
        exact this.symm ▸ hi
      rw [ite_eq_left hl]
      omega
    · have hl : ¬ leftSide U p i := fun h' => h fun j => h' j (by omega)
      rw [ite_eq_right hl]
      omega

theorem control {U : Set (Label m n)} {f : Word m → ℕ} {x y : Label m n} {k : ℕ}
    (hw : Near (host m n) U x y k) (hs : smooth f) (hf : fits U f)
    (dip : Pair m → Prop) : raise U f dip x ≤ raise U f dip y + k := by
  apply hw.compare
  rintro (a | ⟨p,i⟩) ha (b | ⟨q,j⟩) hb e
  · exact hs a b e
  · exact (height_end hf dip hb e).1
  · exact (height_end hf dip ha e).2
  · change p = q ∧ _ at e
    obtain ⟨rfl, he⟩ := e
    exact height_step f dip ha hb he

theorem gap_smooth (p : Pair m) : smooth (gap p) := by
  intro a b e
  have h := hammingDist_triangle_right p.1 a b
  have g := hammingDist_triangle_right p.2 a b
  unfold gap
  omega

theorem gap_cap (p : Pair m) (a : Word m) : gap p a ≤ m := by
  have h : hammingDist p.1 a ≤ m := by
    simpa using (hammingDist_le_card_fintype (x := p.1) (y := a))
  exact le_trans (min_le_left _ _) h

theorem gap_zero (p : Pair m) : gap p p.1 = 0 ∧ gap p p.2 = 0 := by
  simp [gap]

end ClanBounds
