module

public import Broom.GraphForest

@[expose] public section
open Finset
noncomputable section

namespace Broom

open SimpleGraph

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {o v : V} {w : V → ℝ} {x : ℝ}

omit [DecidableEq V] in
lemma starLeaf (h : G = starGraph o) (ne : v ≠ o) : G.neighborFinset v = {o} := by
  ext u
  rw [mem_neighborFinset, h, starGraph_adj, mem_singleton]
  constructor
  · exact fun e => e.2.resolve_left ne
  · rintro rfl
    exact ⟨ne, Or.inr rfl⟩

lemma starNeighbors (h : G = starGraph o) : G.neighborFinset o = univ.erase o := by
  ext v
  rw [mem_neighborFinset, h, starGraph_adj_center_iff]
  simp [ne_comm]

lemma starDegree (h : G = starGraph o) : G.degree o = Fintype.card V - 1 := by
  rw [← card_neighborFinset_eq_degree, starNeighbors h, card_erase_of_mem (mem_univ o), card_univ]

omit [DecidableEq V] in
lemma starOfLeaves (C : G.Connected) (h : ∀ v ∈ G.neighborFinset o, G.neighborFinset v = {o}) :
    G = starGraph o := by
  have reach {v z : V} (p : G.Walk v z) (hz : z = o) : v = o ∨ G.Adj o v := by
    induction p with
    | nil => exact Or.inl hz
    | @cons a b z e _ ih =>
      rcases ih hz with rfl|hb
      · exact Or.inr e.symm
      have m := (G.mem_neighborFinset b a).mpr e.symm
      rw [h b ((G.mem_neighborFinset o b).mpr hb), mem_singleton] at m
      exact Or.inl m
  have all (v : V) (ne : v ≠ o) : G.Adj o v := by
    obtain ⟨p⟩ := C v o
    exact (reach p rfl).resolve_left ne
  apply SimpleGraph.ext
  funext u v
  apply propext
  rw [starGraph_adj]
  constructor
  · intro a
    refine ⟨a.ne, or_iff_not_imp_left.mpr ?_⟩
    intro hu
    have m := (G.mem_neighborFinset u v).mpr a
    rw [h u ((G.mem_neighborFinset o u).mpr (all u hu)), mem_singleton] at m
    exact m
  · rintro ⟨ne, rfl|rfl⟩
    · exact all v ne.symm
    · exact (all u ne).symm

lemma Peak.starSquare (E : Peak G o x w) (C : G.Connected) :
    (G.degree o : ℝ) ≤ x^2 ∧ ((G.degree o : ℝ) = x^2 ↔ G = starGraph o) := by
  have h (v : V) (hv : v ∈ G.neighborFinset o) : 1 ≤ x*w v := by
    have e : o ∈ G.neighborFinset v := (G.mem_neighborFinset v o).mpr
      ((G.mem_neighborFinset o v).mp hv).symm
    have b := single_le_sum (f := w) (fun i _ => (E.pos i).le) e
    rwa [E.root, E.equation] at b
  have a := Finset.sum_le_sum h
  have b := Finset.sum_eq_sum_iff_of_le h
  rw [sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree, ← mul_sum,
    E.first, ← sq] at a b
  refine ⟨a, b.trans ?_⟩
  constructor
  · intro e
    apply starOfLeaves C
    intro v hv
    have m : o ∈ G.neighborFinset v :=
      (G.mem_neighborFinset v o).mpr ((G.mem_neighborFinset o v).mp hv).symm
    apply E.equalSet (singleton_subset_iff.mpr m)
    rw [sum_singleton, E.root, E.equation, e v hv]
  · intro e v hv
    have m := E.equation v
    rw [starLeaf e ((G.mem_neighborFinset o v).mp hv).symm.ne, sum_singleton, E.root] at m
    exact m

omit [DecidableEq V] in
lemma Peak.bounds (E : Peak G o x w) : 0 ≤ x ∧ x ≤ (G.degree o : ℝ) := by
  have h := sum_le_sum (s := G.neighborFinset o) (fun i _ => E.bound i)
  rw [sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree, E.first] at h
  exact ⟨E.first ▸ sum_nonneg fun i _ => (E.pos i).le, h⟩

lemma Peak.starMass (E : Peak G o x w) (h : G = starGraph o) :
    (∑ v, w v) = 1 + x := by
  have b := E.first
  rw [starNeighbors h, sum_erase_eq_sub (mem_univ o), E.root] at b
  linarith
end

/-- Bounds at a peak and the equality graph for the degree inequality. See `lem:root`. -/
theorem peakRadius {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 3 ≤ Fintype.card V) :
    1 < x ∧ x ≤ G.degree o ∧ 2 ≤ G.degree o ∧ (G.degree o : ℝ) ≤ x^2 ∧
    ((G.degree o : ℝ) = x^2 ↔ G = SimpleGraph.starGraph o) := by
  obtain ⟨q,iff⟩ := E.starSquare C
  obtain ⟨a,b⟩ := E.bounds
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v,ne⟩ := exists_ne o
  have d : 0 < G.degree o := (C o v).degree_pos_left ne.symm
  have l : (1 : ℝ) ≤ G.degree o := by exact_mod_cast (show 1 ≤ G.degree o by omega)
  have h : 1 < x := by
    by_contra! k
    have s := iff.mp (by nlinarith)
    have t := starDegree s
    have j : (2 : ℝ) ≤ G.degree o := by exact_mod_cast (show 2 ≤ G.degree o by omega)
    nlinarith
  have h' : 1 < G.degree o := by exact_mod_cast (h.trans_le b)
  exact ⟨h, b, h', q, iff⟩

/-- A connected graph at a normalized peak meets the scalar optimization hypotheses.
See `lem:root`. -/
theorem graphRootData {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 3 ≤ Fintype.card V) :
    RootData (Fintype.card V) (G.degree o) x (∑ v, w v) := by
  obtain ⟨a,_,b,c,_⟩ := peakRadius G C o x w E hn
  exact ⟨b, G.degree_lt_card_verts o, by linarith, c,
    peakForest G C o x w E _ (le_max_right _ _)⟩


/-- A singleton and an edge have constant normalized weights. See `lem:root`. -/
theorem tinyOrders {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : Fintype.card V ≤ 2) :
    G = SimpleGraph.starGraph o ∧ (∀ v, w v = 1) ∧ x + 1 = Fintype.card V := by
  have s : G = starGraph o := by
    apply starOfLeaves C
    intro v hv
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr ((G.mem_neighborFinset v o).mpr
        ((G.mem_neighborFinset o v).mp hv).symm)
    · rw [card_neighborFinset_eq_degree, card_singleton]
      have := G.degree_lt_card_verts v
      omega
  have a := (E.starSquare C).2.mpr s
  have b := starDegree s
  have c := E.bounds.1
  have h : x + 1 = (Fintype.card V : ℝ) := by
    have p : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
    rcases (show Fintype.card V=1 ∨ Fintype.card V=2 by omega) with t|t
    · rw [b,t] at a
      norm_num at a
      rw [t]
      norm_num
      nlinarith
    · rw [b,t] at a
      norm_num at a
      rw [t]
      norm_num
      nlinarith
  refine ⟨s, ?_, h⟩
  intro v
  by_cases vo : v = o
  · exact vo ▸ E.root
  have t : Fintype.card V = 2 := by
    have z := Fintype.one_lt_card_iff.mpr (show ∃ u v : V, u ≠ v from ⟨v,o,vo⟩)
    omega
  have u := E.equation v
  rw [starLeaf s vo, sum_singleton, E.root] at u
  rw [t] at h
  norm_num at h
  rw [show x=1 by linarith, one_mul] at u
  exact u.symm

/-- The sharp mass inequality and the star equality case for orders through eight.
See `thm:main`. -/
theorem graphStar {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 3 ≤ Fintype.card V) (hu : Fintype.card V ≤ 8) :
    1 + Real.sqrt ((Fintype.card V:ℝ)-1) ≤ ∑ v, w v ∧
    (1 + Real.sqrt ((Fintype.card V:ℝ)-1) = ∑ v, w v ↔ G = SimpleGraph.starGraph o) := by
  have r := graphRootData G C o x w E hn
  have z := starOptimum _ _ _ _ r hu
  have a := (E.starSquare C).2
  have t : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (show 1 ≤ Fintype.card V by omega)
  refine ⟨z.1, ?_⟩
  constructor
  · intro e
    obtain ⟨d,h⟩ := z.2 e
    apply a.mp
    rw [h, Real.sq_sqrt (by linarith), ← d, Nat.cast_add_one]
    ring
  · intro h
    have k := a.mpr h
    rw [starDegree h, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at k
    rw [E.starMass h, k, Real.sqrt_sq r.pos.le]

/-- The star realizes the short-order extremum. See `thm:main`. -/
theorem starAttainment {V : Type} [Fintype V] [DecidableEq V] (o : V)
    (hn : 3 ≤ Fintype.card V) (hu : Fintype.card V ≤ 8) :
    (SimpleGraph.starGraph o).Connected ∧
    ∃ w : V → ℝ, Peak (SimpleGraph.starGraph o) o (Real.sqrt ((Fintype.card V:ℝ)-1)) w ∧
      1 + Real.sqrt ((Fintype.card V:ℝ)-1) = ∑ v, w v := by
  let y := Real.sqrt ((Fintype.card V:ℝ)-1)
  have t : (3:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have a : 1 ≤ y := by
    rw [show y = _ from rfl, Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have p := zero_lt_one.trans_le a
  have b : y^2 = (Fintype.card V:ℝ)-1 := Real.sq_sqrt (by linarith)
  let w : V → ℝ := fun v => if v = o then 1 else 1/y
  have e : w o = 1 := by simp [w]
  have g : Peak (starGraph o) o y w := by
    refine ⟨?_, ?_, e, ?_⟩
    · intro v
      dsimp [w]
      split <;> positivity
    · intro v
      dsimp [w]
      split
      · exact le_rfl
      · exact (div_le_one p).mpr a
    · intro v
      by_cases vo : v = o
      · subst v
        rw [starNeighbors rfl, e, mul_one]
        calc
          _ = ∑ _v ∈ univ.erase o, 1/y := by
            apply sum_congr rfl
            intro u hu
            exact ite_eq_right (mem_erase.mp hu).1
          _ = y := by
            rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ o), card_univ,
              Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one, ← b]
            field_simp
      · rw [starLeaf rfl vo, sum_singleton, e, show w v = 1/y from ite_eq_right vo,
          mul_one_div_cancel p.ne']
  exact ⟨connected_starGraph o, w, g,
    (graphStar _ (connected_starGraph o) o y w g hn hu).2.mpr rfl⟩

end Broom
