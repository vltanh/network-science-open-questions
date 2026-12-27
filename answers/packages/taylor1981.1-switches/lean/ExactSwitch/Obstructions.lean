module

public import ExactSwitch.Move
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section
open Finset

namespace ExactSwitch

variable {V : Type} [Fintype V] [DecidableEq V] {G H : Graph V} {l : Bool} {k : ℕ}

private lemma cycle_matching {G : Graph (Fin 4)} (v : Valid false G) {a b c d : Fin 4}
    (f : Four a b c d) (e : 0 < G a b) (g : 0 < G c d) (u : 0 < G a c)
    (w : 0 < G b d) : MatchingZeros G := by
  unfold Four at f
  have cover (i : Fin 4) : i = a ∨ i = b ∨ i = c ∨ i = d := by
    have q : ({a,b,c,d} : Finset (Fin 4)) = univ := by
      apply eq_univ_of_card
      rcases f with ⟨ab,ac,ad,bc,bd,cd⟩
      simp [ab,ac,ad,bc,bd,cd]
    simpa using show i ∈ ({a,b,c,d} : Finset (Fin 4)) from q.symm ▸ mem_univ i
  intro i j t ij it x y
  have := cover i
  have := cover j
  have := cover t
  have r := v.symm i j
  have s := v.symm i t
  grind

private lemma pendant_isolated {x y t : ℕ} (hx : 0 < x) (hy : 0 < y) (ht : 2 ≤ t)
    (J : Graph (Fin 4)) (s : Step false 1 (pendant x y t) J) : J = pendant x y t := by
  obtain ⟨_, _, v, ⟨⟨X,Y,sh,card⟩,_⟩, a,b,c,d, f, eq⟩ := s
  have u : Four a b c d := f.resolve_left (by decide)
  have ab := eq a b
  have cd := eq c d
  have ac := eq a c
  have bd := eq b d
  obtain ⟨i,j,h,k,m,n⟩ := (show Four a b c d from u)
  simp [edge, i, j, h, k, m, n, Ne.symm i, Ne.symm j, Ne.symm h, Ne.symm k,
    Ne.symm m, Ne.symm n] at ab cd ac bd
  have cmp (r s : Fin 4) :
      (0 < pendant x y t r s → 0 < pendant 1 1 2 r s) ∧
       pendant 1 1 2 r s ≤ pendant x y t r s := by
    fin_cases r <;> fin_cases s <;> simp [pendant] <;> omega
  have force : ∀ a b c d : Fin 4, Four a b c d →
      0 < pendant 1 1 2 a b → 0 < pendant 1 1 2 c d →
      2 ≤ pendant 1 1 2 a b ∧ 2 ≤ pendant 1 1 2 c d := by
    unfold Four
    decide
  have fac := force a b c d u ((cmp a b).1 (by omega)) ((cmp c d).1 (by omega))
  have L := (cmp a b).2
  have R := (cmp c d).2
  have z := (cycle_matching v u (by omega) (by omega) (by omega) (by omega)).size v sh
  simp only [Fintype.card_fin] at card
  omega

/-- A pendant triangle and a chain are separated even without vertex labels.
    `thm:multi` -/
theorem multigraph (a b t : ℕ) (ha : 0 < a) (hb : 0 < b) (ht : 2 ≤ t) :
    Obstruction false (pendant a b t) (chain a b t) := by
  have g : Valid false (pendant a b t) := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i
      fin_cases i <;> rfl
  have h : Valid false (chain a b t) := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i
      fin_cases i <;> rfl
  have stop := pendant_isolated ha hb ht
  refine ⟨g, h, ?_, ?_, ?_, stop, ?_⟩
  · funext i
    fin_cases i <;> simp [degree, Fin.sum_univ_four, pendant, chain]
    omega
  · apply exactOne g (A := {3}) (B := {1,2})
    · exact ⟨by simp, by simp, by decide, by simp [pendant]⟩
    · decide
    · intro S along i j
      have u := along 0 1 ha
      have v := along 0 2 hb
      have w := along 0 3 (by change 0 < t; omega)
      have all (i : Fin 4) : S 0 ↔ S i := by fin_cases i <;> first | rfl | assumption
      exact (all i).symm.trans (all j)
  · apply exactOne h (A := {2}) (B := {1,3})
    · exact ⟨by simp, by simp, by decide, by simp [chain]⟩
    · decide
    · intro S along i j
      have u := along 0 1 ha
      have v := along 0 2 (by change 0 < b + t; omega)
      have w := u.trans (along 1 3 (by change 0 < t; omega))
      have all (i : Fin 4) : S 0 ↔ S i := by fin_cases i <;> first | rfl | assumption
      exact (all i).symm.trans (all j)
  · intro p path
    have full (i : Fin 4) (hi : i ≠ 0) : 0 < pendant a b t 0 i := by
      fin_cases i <;> simp [pendant] at * <;> omega
    have gaps (i : Fin 4) : ∃ j, j ≠ i ∧ chain a b t i j = 0 := by
      fin_cases i
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨0, by decide, rfl⟩
    obtain ⟨j, ne, z⟩ := gaps (p 0)
    have lt := full (p.symm j) (fun e ↦ ne (by rw [← e, p.apply_symm_apply]))
    rw [← path.isolated stop] at lt
    simp [relabel, z] at lt

private lemma ends_isolated (p : ℕ) (J : Graph (Fin 3)) (s : Step true 1 (endLoops p) J) :
    J = endLoops p := by
  obtain ⟨_, _, v, e, a,b,c,d, _, eq⟩ := s
  obtain ⟨⟨r,s,rs,z⟩, m⟩ := (tightOrder v (k := 1) (by decide)).mp e
  have cases : ∀ a b c d : Fin 3,
      let del := fun i j ↦ edge a b i j + edge c d i j
      let ins := fun i j ↦ edge a c i j + edge b d i j
      del 0 2 = 0 → del 1 1 = 0 → del 2 2 = 0 →
      (∀ i j, del i j = ins i j) ∨
      (del 0 1 = 2 + ins 0 1 ∧ ins 0 2 = 0) ∨
      (del 1 2 = 2 + ins 1 2 ∧ ins 0 2 = 0) ∨
      (del 0 1 < 2 + ins 0 1 ∧ del 1 2 < 2 + ins 1 2 ∧ 0 < ins 0 2) := by
    decide
  have noAC := (eq 0 2).1
  have noB := (eq 1 1).1
  have noC := (eq 2 2).1
  have ab := (eq 0 1).2
  have bc := (eq 1 2).2
  have ac := (eq 0 2).2
  simp only [endLoops, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.le_zero] at noAC noB noC ab bc ac
  dsimp only at cases
  rcases cases a b c d noAC noB noC with same | left | right | tri
  · funext i j
    have := same i j
    have := (eq i j).2
    omega
  · have hz := m 0 1 2 (by decide) (by decide) (by omega) (by omega)
    exact absurd hz (by decide)
  · have hz := m 2 0 1 (by decide) (by decide) (by rw [v.symm]; omega) (by rw [v.symm]; omega)
    exact absurd hz (by decide)
  · have cov (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hr := cov r
    have hs := cov s
    have rev := v.symm r s
    grind

/-- A double path with loops at one end cannot reach the path with loops split
    across its center and one end. `thm:pseudo` -/
theorem pseudograph (p : ℕ) (hp : 2 ≤ p) :
    Obstruction true (endLoops p) (splitLoops p) := by
  have g : Valid true (endLoops p) := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i
      fin_cases i
      · exact ⟨p, by change 2 * p = p + p; omega⟩
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
  have h : Valid true (splitLoops p) := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i
      fin_cases i
      · exact ⟨p - 1, by change 2 * (p - 1) = p - 1 + (p - 1); omega⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  refine ⟨g, h, ?_, ?_, ?_, ends_isolated p, ?_⟩
  · funext i
    fin_cases i <;> simp [degree, Fin.sum_univ_three, endLoops, splitLoops]
    omega
  · apply (tightOrder g (by decide : Fintype.card (Fin 3) = 1 + 2)).mpr
    refine ⟨⟨0, 2, by decide, rfl⟩, ?_⟩
    intro i j t ij it x y
    fin_cases i <;> fin_cases j <;> fin_cases t <;> simp [endLoops] at *
  · apply (tightOrder h (by decide : Fintype.card (Fin 3) = 1 + 2)).mpr
    refine ⟨⟨1, 2, by decide, rfl⟩, ?_⟩
    intro i j t ij it x y
    fin_cases i <;> fin_cases j <;> fin_cases t <;> simp [splitLoops] at *
  · intro q path
    have low (i : Fin 3) : splitLoops p i i < 2 * p := by
      fin_cases i <;> simp [splitLoops] <;> omega
    have bad := low (q 0)
    change relabel (splitLoops p) q 0 0 < 2 * p at bad
    rw [path.isolated (ends_isolated p)] at bad
    exact lt_irrefl _ bad

/-- Vertex degrees determine every edge multiplicity in order three for
    loopless multigraphs. `lem:small` -/
theorem smallMultigraph {G H : Graph (Fin 3)} (g : Valid false G) (h : Valid false H)
    (eq : degree G = degree H) : G = H := by
  have row (i : Fin 3) := congrFun eq i
  have diag (i : Fin 3) : G i i = 0 := g.diag i
  have diag' (i : Fin 3) : H i i = 0 := h.diag i
  have x := row 0
  have y := row 1
  have z := row 2
  simp only [degree, Fin.sum_univ_three, diag, diag', g.symm 1 0, g.symm 2 0, g.symm 2 1,
    h.symm 1 0, h.symm 2 0, h.symm 2 1] at x y z
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag, diag', g.symm 1 0, g.symm 2 0, g.symm 2 1, h.symm 1 0, h.symm 2 0, h.symm 2 1] <;>
    omega

end ExactSwitch
