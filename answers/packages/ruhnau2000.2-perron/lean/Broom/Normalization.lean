module

public import Broom.Attainment
public import Broom.Perron

@[expose] public section
open Finset
noncomputable section

namespace Broom

open SimpleGraph

/-- Conversion between peak and sum normalization, including the sum of deficits.
See `thm:main`. -/
theorem normalizePeak {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w) :
    UnitMass G x (fun v => w v / ∑ u, w u) ∧
    (∀ v, w v / (∑ u, w u) ≤ 1 / (∑ u, w u)) ∧
    (∑ v, (1-w v)) = (Fintype.card V:ℝ) - ∑ v, w v := by
  have p : 0 < ∑ u, w u := sum_pos (fun i _ => E.pos i) ⟨o,mem_univ o⟩
  refine ⟨totalNormalization E.pos E.equation p,
    fun v => div_le_div_of_nonneg_right (E.bound v) p.le, ?_⟩
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x : ℝ} {w : V → ℝ}

lemma UnitMass.atPeak (E : UnitMass G x w) {o : V} (h : ∀ v, w v ≤ w o) :
    Peak G o x (fun v => w v / w o) ∧ (∑ v, w v / w o) = 1 / w o := by
  have p := E.pos o
  refine ⟨⟨fun v => div_pos (E.pos v) p, fun v => (div_le_one p).mpr (h v),
    div_self p.ne', ?_⟩, ?_⟩
  · intro v
    simp only [div_eq_mul_inv, ← sum_mul, E.equation, mul_assoc]
  · simp only [div_eq_mul_inv, ← sum_mul, E.total]

private lemma unitMax (C : G.Connected) (E : UnitMass G x w)
    {p : V} {y : ℝ} {f : V → ℝ} (M : Peak G p y f) :
    ∀ v, w v ≤ w p := by
  obtain ⟨_,c,hc,h⟩ := perronUnique G C x y w f E.pos M.pos E.equation M.equation
  intro v
  rw [h v,h p,M.root]
  exact mul_le_mul_of_nonneg_left (M.bound v) hc.le

private lemma shareTransfer (C : G.Connected) (E : UnitMass G x w) (o : V)
    {a : ℝ} (ha : 0 < a) (P : V → Prop)
    (opt : ∀ p : V, ∀ f : V → ℝ, Peak G p x f →
      a ≤ ∑ v, f v ∧ (a = ∑ v, f v ↔ P p))
    (attain : P o → ∃ (y : ℝ) (g : V → ℝ), Peak G o y g) :
    w o ≤ 1/a ∧ (w o = 1/a ↔ P o) := by
  have atMax (v : V) (h : ∀ u, w u ≤ w v) :
      w v ≤ 1/a ∧ (w v = 1/a ↔ P v) := by
    obtain ⟨g,b⟩ := E.atPeak h
    have t := opt v _ g
    rw [b, le_div_iff₀ (E.pos v), eq_div_iff (E.pos v).ne'] at t
    rw [le_div_iff₀ ha, eq_div_iff ha.ne', mul_comm]
    exact t
  obtain ⟨p,_,max⟩ := univ.exists_max_image w ⟨o,mem_univ o⟩
  have h := (atMax p (fun v => max v (mem_univ v))).1
  refine ⟨(max o (mem_univ o)).trans h, ?_⟩
  constructor
  · intro b
    have u : ∀ v, w v ≤ w o := by
      intro v
      rw [b]
      exact (max v (mem_univ v)).trans h
    exact (atMax o u).2.mp b
  · intro t
    obtain ⟨_,_,g⟩ := attain t
    exact (atMax o (unitMax C E g)).2.mpr t
end

/-- Sharp bound at every labelled vertex in sum normalization through order eight.
See `thm:main`. -/
theorem starShare {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (x : ℝ) (w : V → ℝ)
    (E : UnitMass G x w) (hn : 3 ≤ Fintype.card V) (hu : Fintype.card V ≤ 8) (o : V) :
    w o ≤ 1/(1 + Real.sqrt ((Fintype.card V:ℝ)-1)) ∧
    (w o = 1/(1 + Real.sqrt ((Fintype.card V:ℝ)-1)) ↔ G = SimpleGraph.starGraph o) := by
  apply shareTransfer C E o (by positivity : 0 < 1 + Real.sqrt ((Fintype.card V:ℝ)-1))
    (fun p => G = starGraph p) (fun p f h => graphStar G C p x f h hn hu)
  intro d
  obtain ⟨_,w',h,_⟩ := starAttainment o hn hu
  subst G
  refine ⟨Real.sqrt ((Fintype.card V:ℝ)-1),w',?_⟩
  convert h using 1

/-- Sharp bound at every labelled vertex in sum normalization from order nine. See `thm:main`. -/
theorem broomShare {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (x : ℝ) (w : V → ℝ)
    (E : UnitMass G x w) (hn : 9 ≤ Fintype.card V) (o : V)
    (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ (Fintype.card V - 6)) :
    w o ≤ 1/pathCost (Fintype.card V-6) μ ∧
    (w o = 1/pathCost (Fintype.card V-6) μ ↔ RootBroom G o (Fintype.card V-6)) := by
  have a : 0 < pathCost (Fintype.card V-6) μ := by
    rw [pathCost, show Fintype.card V-6 = (Fintype.card V-7)+1 by omega, deepSucc]
    exact add_pos_of_pos_of_nonneg (by linarith)
      (mul_nonneg (ratioBounds hm _).1 (massNonneg hm _))
  apply shareTransfer C E o a (fun p => RootBroom G p (Fintype.card V-6))
    (fun p f h => graphBroom G C p x f h hn μ hm he)
  intro d
  obtain ⟨g,h⟩ := d.eigen hm he
  exact ⟨μ,g,h⟩

/-- Maximum sum of deficits under peak normalization through order eight. See `thm:main`. -/
theorem starDeficit {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 3 ≤ Fintype.card V) (hu : Fintype.card V ≤ 8) :
    (∑ v, (1-w v)) ≤ (Fintype.card V:ℝ) - (1 + Real.sqrt ((Fintype.card V:ℝ)-1)) ∧
    ((∑ v, (1-w v)) = (Fintype.card V:ℝ) - (1 + Real.sqrt ((Fintype.card V:ℝ)-1)) ↔
      G = SimpleGraph.starGraph o) := by
  have b := graphStar G C o x w E hn hu
  rw [(normalizePeak G o x w E).2.2]
  exact ⟨by linarith [b.1], by rw [← b.2]; constructor <;> intro h <;> linarith⟩

/-- Maximum sum of deficits under peak normalization from order nine. See `thm:main`. -/
theorem broomDeficit {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 9 ≤ Fintype.card V)
    (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ (Fintype.card V - 6)) :
    (∑ v, (1-w v)) ≤ (Fintype.card V:ℝ) - pathCost (Fintype.card V-6) μ ∧
    ((∑ v, (1-w v)) = (Fintype.card V:ℝ) - pathCost (Fintype.card V-6) μ ↔
      RootBroom G o (Fintype.card V-6)) := by
  have b := graphBroom G C o x w E hn μ hm he
  rw [(normalizePeak G o x w E).2.2]
  exact ⟨by linarith [b.1], by rw [← b.2]; constructor <;> intro h <;> linarith⟩

end Broom
