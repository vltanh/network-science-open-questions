module

public import TupleAgreement.Panels

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TupleAgreement

variable {X : Type} {m : ℕ}

theorem outcomeVote (hm : 1 ≤ m) (x : X) (p : Panel X m) :
    vote (exception x) p = if x = left p then -1 else if x = right p then 1 else 0 := by
  have ne := different p
  have ha := separate p (show anchor p ⟨0,hm⟩ ∈ anchors p from List.mem_ofFn.mpr ⟨_,rfl⟩)
  by_cases hl : x = left p
  · subst x
    cases m with
    | zero => omega
    | succ j =>
      have hf : anchor p 0 ≠ left p := ha.1
      simp [vote, anchors, List.ofFn_succ, scan, exception, hf, ne.symm]
  by_cases hr : x = right p
  · subst x
    cases m with
    | zero => omega
    | succ j =>
      have hf : anchor p 0 ≠ right p := ha.2
      simp [vote, anchors, List.ofFn_succ, scan, exception, hf, ne, ne.symm]
  have h : exception x (left p) = exception x (right p) := by
    simp [exception,Ne.symm hl,Ne.symm hr]
  rw [vote,constantScan h]
  simp [hl,hr]

variable [Fintype X]

private theorem jointExists (hm : 1 ≤ m) (hn : m + 2 ≤ Fintype.card X) (s t : X) :
    (window m (exception s) (exception t) .joint).Nonempty := by
  by_cases h : s = t
  · subst t
    have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨r,hr⟩ := exists_ne s
    obtain ⟨p,hp,hq⟩ := panel hn hr.symm
    exact ⟨p, (joint _ _ _).2 (by simp [signed,outcomeVote hm,hp])⟩
  obtain ⟨p,hp,hq⟩ := panel hn h
  exact ⟨p, (joint _ _ _).2 (by simp [signed,outcomeVote hm,hp,hq,Ne.symm h])⟩

/-- The joint conditional ratio for partitions with one exceptional singleton, `lem:singleton`. -/
theorem singletonLaw {X : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) (s t : X) :
    (window m (exception s) (exception t) .joint).Nonempty ∧
      index m (exception s) (exception t) .joint = if s = t then 1 else -1 := by
  let u := exception s
  let v := exception t
  let W := window m u v .joint
  have he : W.Nonempty := jointExists hm hn s t
  refine ⟨he, ?_⟩
  have hsign : ∀ p ∈ W, signed u v p = if s = t then 1 else -1 := by
    intro p hp
    have hs := (joint u v p).1 hp
    simp only [u,v,signed,outcomeVote hm] at hs ⊢
    have hd := different p
    split_ifs at hs ⊢ <;> grind
  exact jointRatio he hsign

/-- Averaging the joint ratio under these fixed margins gives 2/n−1, `thm:bias`. -/
theorem bias {X : Type} [Fintype X] {m : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ Fintype.card X) (s : X) :
    (∑ t : X, index m (exception s) (exception t) .joint) / Fintype.card X =
      2 / (Fintype.card X : ℚ) - 1 := by
  have h (t : X) : index m (exception s) (exception t) .joint =
      (if s = t then 2 else 0) - 1 := by
    rw [(singletonLaw hm hn s t).2]
    split <;> norm_num
  have hn' : (0:ℚ) < Fintype.card X := by exact_mod_cast (show 0 < Fintype.card X by omega)
  simp only [h, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const,
    card_univ,nsmul_eq_mul,mul_one]
  rw [sub_div,div_self hn'.ne']

end TupleAgreement
