module

public import GraphExtrema.Profiles

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace GraphExtrema

variable {V : Type}

variable [MetricSpace V]

private theorem cone (a b : V) (r : ℝ) :
    short (fun x => max (-dist a x) (r - dist b x)) := by
  have up (x y : V) :
      max (-dist a x) (r - dist b x) ≤ max (-dist a y) (r - dist b y) + dist x y := by
    apply max_le
    · linarith only [dist_triangle a x y, le_max_left (-dist a y) (r - dist b y)]
    · linarith only [dist_triangle b x y, le_max_right (-dist a y) (r - dist b y)]
  intro x y
  rw [abs_le]
  constructor <;> linarith only [up x y, up y x, dist_comm x y]

private theorem reverseTight {f : V → ℝ} {x y : V} (h : tight f x y) : tight f y x := by
  rwa [tight, abs_sub_comm, dist_comm]

private theorem byDiff {f : V → ℝ} {x y : V} (h : f x - f y = dist x y) : tight f x y := by
  rw [tight, h, abs_of_nonneg dist_nonneg]

/-- Two coordinates recover all distances incident to the triple. See `thm:triple`. -/
theorem coverTriple {X : Type} [MetricSpace X] (a b c : X) (T : Finset X)
    (ht : T.Nonempty) (r : ℝ) (hp : ∀ z ∈ T, profile a b c r z)
    (W : Finset (X → ℝ)) (hw : realizes T W) :
    realizes (insert a (insert b (insert c T))) (insert (first a b c) (insert (second b c r) W)) := by
  obtain ⟨z, hz⟩ := ht
  obtain ⟨_, hdom, he⟩ := hp z hz
  have fa : first a b c a = 0 := by
    rw [first, dist_self, neg_zero, max_eq_left]
    linarith only [dist_triangle_left b c a, dist_comm c a]
  have fb : first a b c b = -dist a b := by
    rw [first, dist_comm c b, max_eq_left]
    linarith
  have fc : first a b c c = dist b c - dist a b := by
    rw [first, dist_self, sub_zero, max_eq_right]
    linarith only [dist_triangle_right a b c]
  have ga : second b c r a = -dist a c := by
    rw [second, dist_comm c a, dist_comm b a, max_eq_left]
    linarith only [hdom, he]
  have gb : second b c r b = -r := by
    rw [second, dist_self, sub_zero, max_eq_right]
    linarith only [he, dist_triangle c b z]
  have gc : second b c r c = 0 := by
    rw [second, dist_self, neg_zero, max_eq_left]
    linarith only [he, dist_triangle b c z]
  have ft (x : X) (hx : x ∈ T) : first a b c x = -dist a x := by
    rw [first, max_eq_left]
    linarith only [(hp x hx).1]
  have gt (x : X) (hx : x ∈ T) : second b c r x = -dist c x := by
    rw [second, max_eq_left]
    linarith only [(hp x hx).2.2]
  let P (x y : X) := tight (first a b c) x y ∨ tight (second b c r) x y
  have rev {x y : X} : P x y → P y x := fun h => h.imp reverseTight reverseTight
  have ab : P a b := .inl (byDiff (by rw [fa, fb]; ring))
  have ac : P a c := .inr (reverseTight (byDiff (by rw [gc, ga, dist_comm c a]; ring)))
  have bc : P b c := .inl (reverseTight (byDiff (by rw [fc, fb, dist_comm c b]; ring)))
  have sa (x : X) (hx : x ∈ T) : P a x := .inl (byDiff (by rw [fa, ft x hx]; ring))
  have sb (x : X) (hx : x ∈ T) : P b x :=
    .inr (byDiff (by rw [gb, gt x hx]; linarith only [(hp x hx).2.2]))
  have sc (x : X) (hx : x ∈ T) : P c x := .inr (byDiff (by rw [gc, gt x hx]; ring))
  constructor
  · intro f hf
    simp only [mem_insert] at hf
    rcases hf with rfl | rfl | h
    · exact cone a c (dist b c - dist a b)
    · exact cone c b (-r)
    exact hw.1 _ h
  intro x hx y hy hxy
  suffices P x y ∨ (x ∈ T ∧ y ∈ T) by
    rcases this with (h | h) | ⟨h1,h2⟩
    · exact ⟨_, mem_insert_self _ _, h⟩
    · exact ⟨_, mem_insert_of_mem (mem_insert_self _ _), h⟩
    obtain ⟨f, hf, eq⟩ := hw.2 x h1 y h2 hxy
    exact ⟨f, mem_insert_of_mem (mem_insert_of_mem hf), eq⟩
  simp only [mem_insert] at hx hy
  rcases hx with rfl | rfl | rfl | hx <;> rcases hy with rfl | rfl | rfl | hy
  · contradiction
  · exact .inl ab
  · exact .inl ac
  · exact .inl (sa _ hy)
  · exact .inl (rev ab)
  · contradiction
  · exact .inl bc
  · exact .inl (sb _ hy)
  · exact .inl (rev ac)
  · exact .inl (rev bc)
  · contradiction
  · exact .inl (sc _ hy)
  · exact .inl (rev (sa _ hx))
  · exact .inl (rev (sb _ hx))
  · exact .inl (rev (sc _ hx))
  · exact .inr ⟨hx, hy⟩

end GraphExtrema
