module

public import Broom.Uniform

@[expose] public section
open Finset
noncomputable section

namespace Broom

variable {n d : ℕ} {x S : ℝ}

lemma RootData.six (R : RootData n 6 x S) (h : 8 ≤ n) {μ : ℝ} (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ (n-6)) :
    pathCost (n-6) μ ≤ S ∧ (pathCost (n-6) μ = S → x = μ) := by
  have a : 2 ≤ x := by
    have b := R.square
    norm_num at b
    nlinarith [R.pos]
  have f := R.forest
  rw [max_eq_right a] at f
  have t := degreeSixBound (n-6) (by omega) μ hm he x (S-1-x) a f
  rwa [show 1+x+(S-1-x) = S by ring] at t

private lemma sixAtEight (R : RootData 8 6 x S) : 1 + Real.sqrt 7 < S := by
  obtain ⟨μ, b, c, e, _⟩ := degreeSixRoot 2 le_rfl
  have hm : 2 ≤ μ := by linarith
  have h : pathCost 2 μ ≤ S := (R.six (by decide) hm e).1
  have k := (pathAntitone 2).2.2 hm (show (2:ℝ) ≤ 5/2 by norm_num) c.le
  have v : pathDeep (5/2) 2 = 4/21 := by norm_num [pathDeep, pathMass, pathRatio]
  have q : Real.sqrt 7 < 1323/500 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  rw [pathCost] at h
  linarith

private lemma noDeeperSmall (R : RootData n d x S) (hn : n ≤ 8) (h : d+1 < n) :
    1 + Real.sqrt ((n:ℝ)-1) < S := by
  rcases le_total x (Real.sqrt 5) with hx|hx
  · exact (smallRadius n d x S R h hx).1 (by omega)
  by_cases k : d ≤ 5
  · exact (lowDegree n d x S R h k hx).1 hn
  have n8 : n = 8 := by omega
  have d6 : d = 6 := by omega
  subst n d
  norm_num
  exact sixAtEight R

/-- For orders through eight the star bound forces a full first layer. See `thm:main`. -/
theorem starOptimum (n d : ℕ) (x S : ℝ) (R : RootData n d x S) (hn : n ≤ 8) :
    1 + Real.sqrt ((n:ℝ)-1) ≤ S ∧
    (1 + Real.sqrt ((n:ℝ)-1) = S → d+1 = n ∧ x = Real.sqrt ((n:ℝ)-1)) := by
  have hn' := R.size
  rcases lt_or_eq_of_le (show d+1 ≤ n by omega) with h|h
  · have t := noDeeperSmall R hn h
    exact ⟨t.le, fun e => False.elim (t.ne e)⟩
  · subst n
    have a : Real.sqrt (((d+1:ℕ):ℝ)-1) ≤ x := by
      rw [Nat.cast_add_one, add_sub_cancel_right, Real.sqrt_le_iff]
      exact ⟨R.pos.le, R.square⟩
    exact ⟨by linarith [R.base], fun _ => ⟨rfl, by linarith [R.base]⟩⟩

private lemma beatStar {μ : ℝ} (hn : 9 ≤ n) (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ (n-6)) :
    pathCost (n-6) μ < 1 + Real.sqrt ((n:ℝ)-1) := by
  rcases eq_or_lt_of_le hn with h|h
  · subst n
    norm_num
    exact upperAtNine μ hm he
  have b := degreeSixUpper (n-6) (by omega) μ hm he
  have a : (10:ℝ) ≤ n := by exact_mod_cast (show 10 ≤ n by omega)
  have k : 3 ≤ Real.sqrt ((n:ℝ)-1) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  linarith [b.1,b.2]

private lemma competitor (R : RootData n d x S) (hn : 9 ≤ n) (hd : d ≠ 6)
    {μ : ℝ} (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ (n-6)) :
    pathCost (n-6) μ < S := by
  have t := degreeSixUpper (n-6) (by omega) μ hm he
  have b := beatStar hn hm he
  have hn' := R.size
  by_cases h : d+1 < n
  · by_cases g : 9 ≤ d
    · have a : (9:ℝ) ≤ d := by exact_mod_cast g
      have z : 3 ≤ x := by nlinarith [R.square,R.pos]
      linarith [t.1,t.2,R.base]
    by_cases k : d=7 ∨ d=8
    · exact t.1.trans (degreeSevenEight n d x S R h k)
    rcases le_total x (Real.sqrt 5) with hx|hx
    · have u := smallRadius n d x S R h hx
      by_cases j : n ≤ 9
      · exact b.trans (u.1 j)
      exact (t.1.trans t.2).trans (u.2 (by omega))
    exact t.1.trans ((lowDegree n d x S R h (by omega) hx).2 hn)
  · have e : n = d+1 := by omega
    have z : Real.sqrt ((n:ℝ)-1) ≤ x := by
      rw [e, Nat.cast_add_one, add_sub_cancel_right, Real.sqrt_le_iff]
      exact ⟨R.pos.le, R.square⟩
    linarith [R.base]

/-- From order nine the degree-six cost is optimal, with both the degree and the
spectral parameter forced by equality. See `thm:main`. -/
theorem broomOptimum (n d : ℕ) (x S : ℝ) (R : RootData n d x S) (hn : 9 ≤ n)
    (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ (n-6)) :
    pathCost (n-6) μ ≤ S ∧ (pathCost (n-6) μ = S → d = 6 ∧ x = μ) := by
  by_cases hd : d = 6
  · subst d
    have h := R.six (by omega) hm he
    exact ⟨h.1, fun e => ⟨rfl, h.2 e⟩⟩
  have t := competitor R hn hd hm he
  exact ⟨t.le, fun e => False.elim (t.ne e)⟩

end Broom
