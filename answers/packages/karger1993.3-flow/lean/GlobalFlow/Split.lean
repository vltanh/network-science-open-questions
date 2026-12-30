module

public import GlobalFlow.Width

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace GlobalFlow

variable {V : Type}

private lemma psum (u : V) (X : Finset V) (r : ℤ) :
    (∑ x ∈ X, port u r x) = if u ∈ X then r else 0 := by
  simp [port]

private lemma leftSlack (c : V → V → ℤ) (b : V → ℤ)
    (U A X : Finset V) (u : V) (r : ℤ) (h : A ⊆ U) (s : X ⊆ A) :
    slack c (left c b (U \ A) u r) A X =
    slack c b U X - (if u ∈ X then r else 0) := by
  have d : Disjoint (A \ X) (U \ A) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (mem_sdiff.mp ha).1
  have e : U \ X = (A \ X) ∪ (U \ A) := by
    ext x
    simp only [mem_sdiff, mem_union]
    have a := @h x
    have b' := @s x
    tauto
  unfold slack left cross
  rw [e]
  simp only [sum_union d, sum_sub_distrib, sum_add_distrib, psum]
  ring

private lemma rightSlack (c : V → V → ℤ) (b : V → ℤ)
    (U A X : Finset V) (v : V) (r : ℤ) (s : X ⊆ U \ A) :
    slack c (right c b A v r) (U \ A) X =
    slack c b U (A ∪ X) - slack c b U A + (if v ∈ X then r else 0) := by
  have d : Disjoint A X := disjoint_left.mpr fun _ ha hx => (mem_sdiff.mp (s hx)).2 ha
  have e : U \ (A ∪ X) = (U \ A) \ X := by ext; simp; tauto
  have parts : (∑ y ∈ A, ∑ x ∈ (U \ A) \ X, c y x) + (∑ x ∈ X, ∑ y ∈ A, c y x)
      = ∑ y ∈ A, ∑ x ∈ U \ A, c y x := by
    rw [sum_comm (s := X), ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_sdiff s
  unfold slack right cross
  rw [e]
  simp only [sum_union d, sum_sub_distrib, sum_add_distrib, psum]
  linarith

/-- `thm:split`. A minimum constrained slack pivot preserves the full interval of closed cut slacks. -/
theorem split (R : V → V → Prop) (c : V → V → ℤ) (b : V → ℤ)
    (U A : Finset V) (u v : V) (M : ℤ)
    (ok : good R c b U M) (opt : pivot R c b U A u v) :
    good R c (left c b (U \ A) u (slack c b U A)) A M ∧
    good R c (right c b A v (slack c b U A)) (U \ A) M := by
  obtain ⟨a,ua,vb,_,best⟩ := opt
  have r := ok.2 _ a
  have vu := (mem_sdiff.mp vb).1
  have va := (mem_sdiff.mp vb).2
  constructor
  · constructor
    · unfold left
      rw [sum_add_distrib, sum_sub_distrib, psum, ite_eq_left ua]
      unfold slack cross
      ring
    intro X h
    have cl : closed R U X := ⟨h.1.trans a.1,fun x hx y hy xy =>
      h.2 x hx y (a.2 x (h.1 hx) y hy xy) xy⟩
    have bounds := ok.2 _ cl
    rw [leftSlack _ _ _ _ _ _ _ a.1 h.1]
    by_cases ux : u ∈ X
    · rw [ite_eq_left ux]
      have lo := best X cl ux (fun vx => va (h.1 vx))
      exact ⟨sub_nonneg.mpr lo, sub_le_self _ r.1 |>.trans bounds.2⟩
    · rw [ite_eq_right ux, sub_zero]
      exact bounds
  · constructor
    · unfold right
      rw [sum_sub_distrib, sum_add_distrib, psum, ite_eq_left vb, sum_comm (s := U \ A)]
      unfold slack cross
      linarith [sum_sdiff (f := b) a.1, ok.1]
    intro X h
    have cl : closed R U (A ∪ X) := by
      refine ⟨union_subset a.1 (h.1.trans sdiff_subset), ?_⟩
      intro x hx y hy xy
      by_cases ya : y ∈ A
      · exact mem_union_left _ ya
      rcases mem_union.mp hx with xa | xx
      · exact mem_union_left _ (a.2 _ xa _ hy xy)
      · exact mem_union_right _ (h.2 _ xx _ (mem_sdiff.mpr ⟨hy,ya⟩) xy)
    have bounds := ok.2 _ cl
    rw [rightSlack _ _ _ _ _ _ _ h.1]
    by_cases vx : v ∈ X
    · rw [ite_eq_left vx, sub_add_cancel]
      exact bounds
    · rw [ite_eq_right vx, add_zero]
      have lo := best _ cl (mem_union_left _ ua) (fun h' => (mem_union.mp h').elim va vx)
      exact ⟨sub_nonneg.mpr lo, sub_le_self _ r.1 |>.trans bounds.2⟩

end GlobalFlow
