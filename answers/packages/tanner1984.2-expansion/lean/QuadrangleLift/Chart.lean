module

public import QuadrangleLift.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace QuadrangleLift

variable {K : Type} [Field K]

private abbrev p1 (x : K) : Label K := some (x, none)
private abbrev p2 (x y : K) : Label K := some (x, some (y, none))
private abbrev p3 (x y z : K) : Label K := some (x, some (y, some z))

private def point : Label K → Option K → Label K
  | none, none => none
  | none, some x => p1 x
  | some (_, none), none => none
  | some (a, none), some b => p2 a b
  | some (x, some (_, none)), none => p1 x
  | some (x, some (r, none)), some y => p3 x y r
  | some (a, some (b, some _)), none => p2 a b
  | some (a, some (b, some c)), some x =>
      p3 x (x * a - b) (x * (b - (x * a - b)) - c)

private lemma point_line (x : Label K) (i : Option K) : ∃ j, point (line x i) j = x := by
  rcases x with _ | ⟨u, _ | ⟨v, _ | w⟩⟩ <;> cases i
  · exact ⟨none, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some u, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some v, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some v, rfl⟩
  · refine ⟨some u, ?_⟩
    simp [line, point, p3]

private lemma line_point (L : Label K) (i : Option K) : incidence K (point L i) L := by
  rcases L with _ | ⟨u, _ | ⟨v, _ | w⟩⟩ <;> cases i
  · exact ⟨none, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some u, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some v, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some w, rfl⟩
  · refine ⟨some u, ?_⟩
    simp [line, point, p3]

private lemma line_injective (x : Label K) : Function.Injective (line x) := by
  intro i j
  rcases x with _ | ⟨u, _ | ⟨v, _ | w⟩⟩ <;> cases i <;> cases j <;> simp [line]
  grind

private lemma point_injective (L : Label K) : Function.Injective (point L) := by
  intro i j
  rcases L with _ | ⟨u, _ | ⟨v, _ | w⟩⟩ <;> cases i <;> cases j <;>
    simp [point, p1, p2, p3]
  grind

private lemma regular [Fintype K] : Uniform (incidence K) (Fintype.card K + 1) := by
  constructor
  · intro x
    have hh : neighbors (incidence K) {x} = univ.image (line x) := by
      ext L
      simp [neighbors, incidence]
    rw [hh, card_image_of_injective _ (line_injective x), card_univ, Fintype.card_option]
  · intro L
    have hh : neighbors (flip (incidence K)) {L} = univ.image (point L) := by
      ext x
      simp only [neighbors, flip, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left,
        mem_image]
      constructor
      · rintro ⟨i, rfl⟩
        exact point_line x i
      · rintro ⟨i, rfl⟩
        exact line_point L i
    rw [hh, card_image_of_injective _ (point_injective L), card_univ, Fintype.card_option]

private lemma affine (x y r a b c : K) (hb : x * a - y = b) (hc : x * (b - y) - r = c) :
    incidence K (p3 x y r) (p3 a b c) :=
  ⟨some a, by simp [line, p3, hb, hc]⟩

private lemma affine_pair (x y r u z v : K)
    (he : r + x * y - (v + u * z) = y * u - x * z) :
    ∃ L, incidence K (p3 x y r) L ∧ incidence K (p3 u z v) L := by
  by_cases h : u = x
  · subst u
    have hv : v = r := by linear_combination -he
    subst v
    exact ⟨p2 x r, ⟨none, rfl⟩, ⟨none, rfl⟩⟩
  · let p := (z - y) / (u - x)
    let b := x * p - y
    have hp : p * (u - x) = z - y := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    have hb : u * p - z = b := by unfold b; linear_combination hp
    refine ⟨p3 p b (x * (b - y) - r), ⟨some p, rfl⟩, affine _ _ _ _ _ _ hb ?_⟩
    unfold b
    linear_combination he + x * hp

private def reaches (P L : Label K) : Prop :=
  ∃ M Q, incidence K P M ∧ incidence K Q M ∧ incidence K Q L

private lemma reaches_two (x y r u v : K) : reaches (p3 x y r) (p2 u v) := by
  by_cases h : u = x
  · subst u
    exact ⟨p2 x r, p1 x, ⟨none, rfl⟩, ⟨some r, rfl⟩, ⟨some v, rfl⟩⟩
  · let p := (r - v - 2 * (u - x) * y) / (u - x) ^ 2
    let b := x * p - y
    have hp : p * (u - x) ^ 2 = r - v - 2 * (u - x) * y :=
      div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr h))
    refine ⟨p3 p b (x * (b - y) - r), p3 u (u * p - b) v, ⟨some p, rfl⟩,
      affine _ _ _ _ _ _ (by simp) ?_, ⟨none, rfl⟩⟩
    unfold b
    linear_combination -hp

private lemma reaches_three (x y r a b c : K) : reaches (p3 x y r) (p3 a b c) := by
  by_cases h : x * a - y = b
  · exact ⟨p3 a b (x * (b - y) - r), p2 a b, affine _ _ _ _ _ _ h rfl,
      ⟨some _, rfl⟩, ⟨some c, rfl⟩⟩
  · let u := (r + x * y + c - x * b) / (b + y - x * a)
    let z := u * a - b
    let v := u * (b - z) - c
    have hu : u * (b + y - x * a) = r + x * y + c - x * b :=
      div_mul_cancel₀ _ (by intro H; apply h; linear_combination -H)
    obtain ⟨M, hM, hQ⟩ := affine_pair x y r u z v (by
      unfold v z
      linear_combination -hu)
    exact ⟨M, p3 u z v, hM, hQ, affine _ _ _ _ _ _ (by simp [z]) (by simp [v])⟩

private lemma reaches_last (a b p q t : K) : reaches (p2 a b) (p3 p q t) := by
  by_cases h : a = p
  · subst p
    exact ⟨p1 a, p2 a q, ⟨none, rfl⟩, ⟨none, rfl⟩, ⟨some t, rfl⟩⟩
  · let x := (b - q) / (a - p)
    let y := x * p - q
    let r := x * (q - y) - t
    have hx : x * (a - p) = b - q := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    have hb : x * a - y = b := by unfold y; linear_combination hx
    exact ⟨p3 a b (x * (b - y) - r), p3 x y r, ⟨some _, rfl⟩, affine _ _ _ _ _ _ hb rfl,
      affine _ _ _ _ _ _ (by simp [y]) (by simp [r])⟩

private lemma reach (P L : Label K) : reaches P L := by
  rcases P with _ | ⟨x, _ | ⟨y, _ | r⟩⟩ <;> rcases L with _ | ⟨a, _ | ⟨b, _ | c⟩⟩
  · exact ⟨none, none, ⟨none, rfl⟩, ⟨none, rfl⟩, ⟨none, rfl⟩⟩
  · exact ⟨none, none, ⟨none, rfl⟩, ⟨none, rfl⟩, ⟨some a, rfl⟩⟩
  · exact ⟨none, p1 a, ⟨none, rfl⟩, ⟨none, rfl⟩, ⟨some b, rfl⟩⟩
  · exact ⟨p1 a, p2 a b, ⟨some a, rfl⟩, ⟨none, rfl⟩, ⟨some c, rfl⟩⟩
  · exact ⟨none, none, ⟨none, rfl⟩, ⟨none, rfl⟩, ⟨none, rfl⟩⟩
  · exact ⟨none, none, ⟨none, rfl⟩, ⟨none, rfl⟩, ⟨some a, rfl⟩⟩
  · exact ⟨none, p1 a, ⟨none, rfl⟩, ⟨none, rfl⟩, ⟨some b, rfl⟩⟩
  · let z := x * a - b
    let v := x * (b - z) - c
    exact ⟨p2 x v, p3 x z v, ⟨some v, rfl⟩, ⟨none, rfl⟩,
      affine _ _ _ _ _ _ (by simp [z]) (by simp [v])⟩
  · exact ⟨p1 x, none, ⟨none, rfl⟩, ⟨some x, rfl⟩, ⟨none, rfl⟩⟩
  · exact ⟨p1 x, none, ⟨none, rfl⟩, ⟨some x, rfl⟩, ⟨some a, rfl⟩⟩
  · let z := a * x - y
    exact ⟨p3 x y (a * (y - z) - b), p3 a z b, ⟨some _, rfl⟩,
      affine _ _ _ _ _ _ (by simp [z]) rfl, ⟨none, rfl⟩⟩
  · exact reaches_last x y a b c
  · exact ⟨p2 x r, p1 x, ⟨none, rfl⟩, ⟨some r, rfl⟩, ⟨none, rfl⟩⟩
  · let t := x * (x * a - y - y) - r
    exact ⟨p3 a (x * a - y) t, p2 a (x * a - y), ⟨some a, rfl⟩, ⟨some t, rfl⟩,
      ⟨none, rfl⟩⟩
  · exact reaches_two x y r a b
  · exact reaches_three x y r a b c

/-- The coordinate incidence is regular and attains the bipartite Moore bound. See `lem:chart`. -/
theorem chart (K : Type) [Field K] [Fintype K] :
    Quadrangle (incidence K) (Fintype.card K) := by
  refine ⟨?_, regular, reach⟩
  simp [Label]
  ring

private def source : Bool × Option K → Label K
  | (false, none) => none
  | (false, some r) => p3 0 0 r
  | (true, none) => p1 0
  | (true, some a) => p2 a 0

private def target : Option K × Option K → Label K
  | (none, none) => none
  | (none, some r) => p2 0 r
  | (some a, none) => p1 a
  | (some a, some r) => p3 a 0 r

private lemma source_injective : Function.Injective (source (K := K)) := by
  rintro ⟨b, x⟩ ⟨c, y⟩
  cases b <;> cases c <;> cases x <;> cases y <;> simp [source, p1, p2, p3]

private lemma grid_line (i : Bool × Option K) (j : Option K) :
    ∃ k, target k = line (source i) j := by
  rcases i with ⟨_ | _, _ | r⟩ <;> rcases j with _ | a
  · exact ⟨(none, none), rfl⟩
  · exact ⟨(some a, none), rfl⟩
  · exact ⟨(none, some r), rfl⟩
  · exact ⟨(some a, some (-r)), by simp [target, line, source, p3]⟩
  · exact ⟨(none, none), rfl⟩
  · exact ⟨(none, some a), rfl⟩
  · exact ⟨(some r, none), rfl⟩
  · exact ⟨(some r, some a), rfl⟩

/-- A grid of inputs meets at most the square of the degree in lines. See `lem:grid`. -/
theorem grid (K : Type) [Field K] [Fintype K] :
    ∃ S : Finset (Label K), S.card = 2 * (Fintype.card K + 1) ∧
      (neighbors (incidence K) S).card ≤ (Fintype.card K + 1) ^ 2 := by
  refine ⟨univ.image source, ?_, ?_⟩
  · rw [card_image_of_injective _ source_injective]
    simp
  · have hs : neighbors (incidence K) (univ.image source) ⊆ univ.image target := by
      intro L hL
      obtain ⟨_, P, hP, j, rfl⟩ := mem_filter.mp hL
      obtain ⟨i, _, rfl⟩ := mem_image.mp hP
      obtain ⟨k, hk⟩ := grid_line i j
      exact mem_image.mpr ⟨k, mem_univ _, hk⟩
    refine ((card_le_card hs).trans card_image_le).trans ?_
    simp [sq]

end QuadrangleLift
