module

public import CliqueSubdivisions.J1Base

@[expose] public section

namespace CliqueSubdivisions.Arrival.TimeChange

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {r k : ℕ} {T ε a b u : ℝ} {x y : ℝ → Fin r → ℕ}

private lemma total_lt {v w : Fin r → ℕ} (h : v < w) : (∑ i, v i) < ∑ i, w i := by
  obtain ⟨hle,i,hi⟩ := Pi.lt_def.mp h
  exact sum_lt_sum (fun j _ => hle j) ⟨i,mem_univ _,hi⟩

/-- Take the first time at the upper value, or the right endpoint for a constant cell. -/
private lemma knot (hx : RegularCount x) (hab : a < b)
    (hj : (∑ i, x b i) ≤ (∑ i, x a i) + 1) :
    ∃ c : ℝ, a < c ∧ c ≤ b ∧ x c = x b ∧ (x a = x b → c = b) ∧
      ∀ u ∈ Set.Ico a c, x u = x a := by
  by_cases he : x a = x b
  · refine ⟨b,hab,le_rfl,rfl,fun _ => rfl,?_⟩
    intro u hu
    exact le_antisymm ((hx.1 hu.2.le).trans_eq he.symm) (hx.1 hu.1)
  let S := {u : ℝ | a ≤ u ∧ x u = x b}
  have hb : b ∈ S := ⟨hab.le,rfl⟩
  have hn : S.Nonempty := ⟨b,hb⟩
  have hl : BddBelow S := ⟨a,fun _ h => h.1⟩
  have ha : a ≤ sInf S := le_csInf hn fun _ h => h.1
  have hc : x (sInf S) = x b := by
    obtain ⟨s,hs,hx'⟩ := hx.2 (sInf S)
    obtain ⟨u,hu,ht⟩ := exists_lt_of_csInf_lt hn hs
    exact (hx' u ⟨csInf_le hl hu,ht⟩).symm.trans hu.2
  have ha' : a < sInf S := ha.lt_of_ne fun h => he ((congrArg x h).trans hc)
  refine ⟨sInf S,ha',csInf_le hl hb,hc,fun h => (he h).elim,?_⟩
  intro u hu
  have h₁ : x u < x b :=
    ((hx.1 hu.2.le).trans_eq hc).lt_of_ne fun h => hu.2.not_ge (csInf_le hl ⟨hu.1,h⟩)
  by_contra h
  have h₂ := total_lt ((hx.1 hu.1).lt_of_ne (Ne.symm h))
  have h₃ := total_lt h₁
  omega

/-- Knots mark the beginnings of successive plateaux and the ends of constant cells. -/
structure Knots (x : ℝ → Fin r → ℕ) (t p : Fin (k+1) → ℝ) : Prop where
  start : p 0 = t 0
  lower : ∀ i : Fin k, t i.castSucc < p i.succ
  upper : ∀ i, p i ≤ t i
  value : ∀ i, x (p i) = x (t i)
  flat : ∀ i : Fin k, x (t i.castSucc) = x (t i.succ) → p i.succ = t i.succ
  before : ∀ i : Fin k, ∀ u ∈ Set.Ico (t i.castSucc) (p i.succ), x u = x (t i.castSucc)

variable {t p q : Fin (k+1) → ℝ}

lemma knots (hx : RegularCount x) (ht : StrictMono t)
    (hj : ∀ i : Fin k, (∑ a, x (t i.succ) a) ≤ (∑ a, x (t i.castSucc) a) + 1) :
    ∃ p, Knots x t p := by
  choose c hl hu hv hf hb using fun i : Fin k => knot hx (ht Fin.castSucc_lt_succ) (hj i)
  let p : Fin (k+1) → ℝ := Fin.cases (t 0) c
  refine ⟨p,rfl,hl,?_,?_,hf,hb⟩
  · exact Fin.forall_fin_succ.mpr ⟨le_rfl,hu⟩
  exact Fin.forall_fin_succ.mpr ⟨rfl,hv⟩

lemma Knots.strict (h : Knots x t p) (i : Fin k) : p i.castSucc < p i.succ :=
  (h.upper i.castSucc).trans_lt (h.lower i)

lemma Knots.terminal (h : Knots x t p) (hx : RegularCount x) (ht : StrictMono t)
    (hT : t (Fin.last k) = T) (hf : ∃ j, t j < T ∧ x (t j) = x T) :
    p (Fin.last k) = T := by
  subst T
  obtain ⟨j,hj,hf⟩ := hf
  suffices ∀ i, t j < t i → x (t j) = x (t i) → p i = t i from this _ hj hf
  refine Fin.forall_fin_succ.mpr ⟨fun _ _ => h.start,?_⟩
  intro i hi he
  have hji := Fin.le_castSucc_iff.mpr (ht.lt_iff_lt.mp hi)
  apply h.flat
  exact le_antisymm (hx.1 (ht Fin.castSucc_lt_succ).le)
    (he.symm.le.trans (hx.1 (ht.monotone hji)))

lemma Knots.between (h : Knots x t p) (hx : RegularCount x) (i : Fin k)
    (hu : u ∈ Set.Ico (p i.castSucc) (p i.succ)) : x u = x (t i.castSucc) := by
  rcases le_total (t i.castSucc) u with he|he
  · exact h.before i u ⟨he,hu.2⟩
  exact le_antisymm (hx.1 he) ((h.value _).symm.le.trans (hx.1 hu.1))

lemma Knots.close (h : Knots x t p) (h' : Knots y t q) (hε : 0 ≤ ε)
    (hm : ∀ i : Fin k, t i.succ - t i.castSucc ≤ ε) : ∀ i, |q i - p i| ≤ ε := by
  refine Fin.forall_fin_succ.mpr ⟨by simpa only [h.start,h'.start,sub_self,abs_zero] using hε,?_⟩
  intro i
  apply abs_le.mpr
  constructor <;>
    linarith only [h.lower i,h'.lower i,h.upper i.succ,h'.upper i.succ,hm i]

end

end CliqueSubdivisions.Arrival.TimeChange
