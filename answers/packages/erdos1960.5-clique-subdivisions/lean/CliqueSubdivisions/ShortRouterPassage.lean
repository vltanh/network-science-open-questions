module

public import CliqueSubdivisions.ShortBase

@[expose] public section

namespace CliqueSubdivisions.Short

open Finset Arms
open scoped BigOperators Classical

noncomputable section

variable {s : ℕ} {G : SimpleGraph (Fin s)} {A : Fin s → Prop} {x y z : Fin s}
  {t k : ℕ}

/-- A walk inside the allowed vertices, with idle steps for waits and loops. -/
inductive Passage (G : SimpleGraph (Fin s)) (A : Fin s → Prop) :
    ℕ → Fin s → Fin s → Prop
  | start {x : Fin s} (hx : A x) : Passage G A 0 x x
  | next {t : ℕ} {x y z : Fin s} (pre : Passage G A t x y)
      (hop : y = z ∨ G.Adj y z) (hz : A z) : Passage G A (t+1) x z

lemma Passage.finish (h : Passage G A t x y) : A y := by
  cases h <;> assumption

lemma Passage.mono (h : Passage G A t x y) (ht : t ≤ k) : Passage G A k x y := by
  induction ht with
  | refl => exact h
  | step _ ih => exact .next ih (Or.inl rfl) h.finish

lemma Passage.join (h : Passage G A t x y) (h' : Passage G A k y z) :
    Passage G A (t+k) x z := by
  induction h' with
  | start => exact h
  | next _ he hz ih => exact .next (ih h) he hz

lemma Passage.reverse (h : Passage G A t x y) : Passage G A t y x := by
  induction h with
  | start hx => exact .start hx
  | @next t x y z pre he hz ih =>
    have edge : Passage G A 1 z y :=
      .next (.start hz) (he.imp Eq.symm (fun h => h.symm)) pre.finish
    rw [Nat.add_comm]
    exact edge.join ih

private def Track (G : SimpleGraph (Fin s)) (A : Fin s → Prop) (t : ℕ) (x y : Fin s) :=
  ∃ (l : ℕ) (g : ℕ → Fin s), l ≤ t ∧ g 0 = x ∧ g l = y ∧
    (∀ u, u < l → G.Adj (g u) (g (u+1))) ∧ (∀ u, u ≤ l → A (g u)) ∧
    (∀ u v, u ≤ l → v ≤ l → g u = g v → u = v)

private lemma Track.next (h : Track G A t x y) (he : y = z ∨ G.Adj y z) (hz : A z) :
    Track G A (t+1) x z := by
  obtain ⟨l,g,hl,hx,hy,hadj,ha,hinj⟩ := h
  by_cases hv : ∃ u ≤ l, g u = z
  · obtain ⟨u,hu,he'⟩ := hv
    exact ⟨u,g,by omega,hx,he',fun r hr => hadj r (hr.trans_le hu),fun r hr => ha r (hr.trans hu),
      fun r s hr hs => hinj r s (hr.trans hu) (hs.trans hu)⟩
  have hed := he.resolve_left fun eq => hv ⟨l,le_rfl,hy.trans eq⟩
  let p (u : ℕ) := if u ≤ l then g u else z
  have hlast : p (l+1) = z := by simp [p]
  have hpre (u : ℕ) (hu : u ≤ l) : p u = g u := ite_eq_left hu
  have hne (u : ℕ) (hu : u ≤ l) : p u ≠ p (l+1) :=
    fun h => hv ⟨u,hu,(hpre _ hu).symm.trans (h.trans hlast)⟩
  refine ⟨l+1,p,by omega,(hpre _ (Nat.zero_le l)).trans hx,hlast,?_,?_,?_⟩
  · intro u hu
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hu) with rfl | hu'
    · rw [hpre _ le_rfl,hy,hlast]; exact hed
    rw [hpre _ hu'.le,hpre _ hu']
    exact hadj u hu'
  · intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu'
    · rw [hlast]; exact hz
    rw [hpre _ (Nat.le_of_lt_succ hu')]
    exact ha _ (Nat.le_of_lt_succ hu')
  intro u v hu hv heq
  rcases eq_or_lt_of_le hu with rfl | hu'
  · by_contra hn
    exact hne v (by omega) heq.symm
  rcases eq_or_lt_of_le hv with rfl | hv'
  · exact (hne u (by omega) heq).elim
  rw [hpre _ (Nat.le_of_lt_succ hu'),hpre _ (Nat.le_of_lt_succ hv')] at heq
  exact hinj _ _ (by omega) (by omega) heq

private lemma Passage.track (h : Passage G A t x y) : Track G A t x y := by
  induction h with
  | @start x hx =>
    exact ⟨0,fun _ => x,le_rfl,rfl,rfl,fun _ ht => by omega,fun _ _ => hx,fun _ _ _ _ _ => by omega⟩
  | next _ he hz ih => exact ih.next he hz

lemma Passage.route (h : Passage G A t x y) (hne : x ≠ y) :
    ∃ p : Route G x y t, ∀ v, Interior p v → v ≠ x ∧ v ≠ y ∧ A v := by
  obtain ⟨l,g,hl,hx,hy,hadj,ha,hinj⟩ := h.track
  have hpos : 0 < l := by
    by_contra! hn
    exact hne (hx.symm.trans (by rw [show l = 0 by omega] at hy; exact hy))
  refine ⟨⟨l,hpos,hl,g,hx,hy,hadj,hinj⟩,?_⟩
  rintro v ⟨u,hu,hu',rfl⟩
  change u < l at hu'
  refine ⟨?_,?_,ha u hu'.le⟩
  · intro he
    exact hu.ne (hinj 0 u (by omega) hu'.le (hx.trans he.symm))
  intro he
  exact hu'.ne (hinj u l hu'.le le_rfl (he.trans hy.symm))

end

end CliqueSubdivisions.Short
