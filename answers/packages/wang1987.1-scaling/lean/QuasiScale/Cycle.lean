module

public import QuasiScale.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace QuasiScale


/-- A positive homogeneous start makes the column complement vanish. See `lem:singular`. -/
theorem singular :
    let z : V := (11/75-1/4, 4/75-1/4)
    let y := scale true (start z)
    pos (start z) ∧ y.1 = 11/12 ∧ y.2.1 = 1/12 ∧ y.2.2 = 7/15 ∧
      1-(y.1+y.2.1) = 0 ∧ ¬ safe true z := by
  norm_num [scale, start, pos, safe]

variable {f g : V → ℝ} {a b : ℝ} {u v : V → ℝ}

private lemma constant (c : ℝ) : jet (fun _ => c) c (fun _ => 0) :=
  ⟨rfl, 0, hasFDerivAt_const c 0, fun _ => rfl⟩

private lemma jet.cast (h : jet f a u) (ha : a = b) (he : ∀ z, u z = v z) :
    jet f b v := by
  rw [← ha, ← funext he]
  exact h

private lemma jet.add (h : jet f a u) (k : jet g b v) :
    jet (fun z => f z + g z) (a+b) (fun z => u z + v z) := by
  obtain ⟨p,l,hl,el⟩ := h
  obtain ⟨q,r,hr,er⟩ := k
  exact ⟨by simp [p,q], l+r, hl.add hr, fun z => by simp [el,er]⟩

private lemma jet.sub (h : jet f a u) (k : jet g b v) :
    jet (fun z => f z - g z) (a-b) (fun z => u z - v z) := by
  obtain ⟨p,l,hl,el⟩ := h
  obtain ⟨q,r,hr,er⟩ := k
  exact ⟨by simp [p,q], l-r, hl.sub hr, fun z => by simp [el,er]⟩

private lemma jet.mul (h : jet f a u) (k : jet g b v) :
    jet (fun z => f z * g z) (a*b) (fun z => a*v z + b*u z) := by
  obtain ⟨p,l,hl,el⟩ := h
  obtain ⟨q,r,hr,er⟩ := k
  exact ⟨by simp [p,q], _, hl.mul hr, fun z => by simp [el,er,p,q]⟩

private lemma jet.inv (h : jet f a u) (ha : a ≠ 0) :
    jet (fun z => (f z)⁻¹) a⁻¹ (fun z => -(a^2)⁻¹*u z) := by
  obtain ⟨p,l,hl,el⟩ := h
  have hd := (hasDerivAt_inv (show f 0 ≠ 0 by rw [p]; exact ha)).comp_hasFDerivAt 0 hl
  exact ⟨by simp [p], _, hd, fun z => by simp [el,p]⟩

private lemma jet.div (h : jet f a u) (k : jet g b v) (hb : b ≠ 0) :
    jet (fun z => f z / g z) (a/b) (fun z => a*(-(b^2)⁻¹*v z) + b⁻¹*u z) := by
  simp only [div_eq_mul_inv]
  exact h.mul (k.inv hb)

private lemma jet.root (h : jet f 1 (fun _ => 0)) :
    jet (fun z => Real.sqrt (f z)) 1 (fun _ => 0) := by
  obtain ⟨p,l,hl,el⟩ := h
  exact ⟨by simp [p], _, hl.sqrt (by simp [p]), fun z => by simp [el]⟩

private def triple (y : V → Table) (i j k : V → ℝ) :=
  jet (fun z => (y z).1) (1/4) i ∧ jet (fun z => (y z).2.1) (1/4) j ∧
    jet (fun z => (y z).2.2) (1/4) k

private lemma first :
    triple start Prod.fst Prod.snd (fun z => -z.1-2*z.2) := by
  have i : jet Prod.fst 0 Prod.fst := ⟨rfl, _, hasFDerivAt_fst, fun _ => rfl⟩
  have j : jet Prod.snd 0 Prod.snd := ⟨rfl, _, hasFDerivAt_snd, fun _ => rfl⟩
  refine ⟨((constant (1/4)).add i).cast (by norm_num) (by intro; ring),
    ((constant (1/4)).add j).cast (by norm_num) (by intro; ring), ?_⟩
  exact (((constant (1/4)).sub i).sub ((constant 2).mul j)).cast
    (by norm_num) (by intro; ring)

private lemma step (fast : Bool) {y : V → Table} {i j k : V → ℝ} (h : triple y i j k) :
    triple (fun z => scale fast (y z))
      (fun z => i z - (if fast then 1 else 1/2)*(i z+j z))
      j (fun z => k z + (i z+j z)/2) := by
  obtain ⟨m,x,n⟩ := h
  have hp := m.add x
  have he : jet (fun z => (1/2)/((y z).1+(y z).2.1)) 1
      (fun z => -2*(i z+j z)) :=
    ((constant (1/2)).div hp (by norm_num)).cast (by norm_num) (by intro; ring)
  have hf : jet (fun z => (1/2)/(1-((y z).1+(y z).2.1))) 1
      (fun z => 2*(i z+j z)) :=
    ((constant (1/2)).div ((constant 1).sub hp) (by norm_num)).cast
      (by norm_num) (by intro; ring)
  have hef := (he.mul hf).cast (b := 1) (v := fun _ => 0) (by norm_num) (by intro; ring)
  refine ⟨?_, ?_, (n.mul hf).cast (by norm_num) (by intro; ring)⟩
  · cases fast
    · exact (m.mul he).cast (by norm_num) (by intro; norm_num; ring)
    · exact (m.mul (he.mul he)).cast (by norm_num) (by intro; norm_num; ring)
  · cases fast
    · exact (x.mul hef.root).cast (by norm_num) (by intro; ring)
    · exact (x.mul hef).cast (by norm_num) (by intro; ring)

private lemma good {y : V → Table} {i j k : V → ℝ} (h : triple y i j k) :
    ∀ᶠ z in nhds (0 : V), pos (y z) := by
  obtain ⟨⟨m,_,hm,_⟩,⟨x,_,hx,_⟩,⟨n,_,hn,_⟩⟩ := h
  simp only at m x n
  have P := hm.continuousAt
  have Q := hx.continuousAt
  have R := hn.continuousAt
  exact (continuousAt_const.eventually_lt P (by rw [m]; norm_num)).and
    ((continuousAt_const.eventually_lt Q (by rw [x]; norm_num)).and
      ((continuousAt_const.eventually_lt R (by rw [n]; norm_num)).and
       ((P.add Q).eventually_lt continuousAt_const (by simp [m,x]; norm_num))))

/-- Cycle derivatives at the quarter fit and a neighborhood of admissible states. See `thm:derivative`. -/
theorem derivative (fast : Bool) :
    (∃ l : V →L[ℝ] V, HasFDerivAt (cycle fast) l 0 ∧ ∀ z, l z = linear fast z) ∧
    cycle fast 0 = 0 ∧ ∀ᶠ z in nhds (0 : V), safe fast z := by
  have s := step fast first
  have t := step fast s
  have r := step fast t
  have w := (constant 1).sub t.1
  have d := w.add ((constant 3).mul (((constant 2).mul r.2.1).add r.2.2))
  have a : jet (fun z => (cycle fast z).1) 0 (fun z => (linear fast z).1) := by
    refine ((w.div d (by norm_num)).sub (constant (1/4))).cast (by norm_num) ?_
    intro z
    cases fast <;> norm_num [linear] <;> ring
  have b : jet (fun z => (cycle fast z).2) 0 (fun z => (linear fast z).2) := by
    refine ((((constant 3).mul r.2.1).div d (by norm_num)).sub (constant (1/4))).cast
      (by norm_num) ?_
    intro z
    cases fast <;> norm_num [linear] <;> ring
  obtain ⟨p,l,hl,el⟩ := a
  obtain ⟨q,j,hj,ej⟩ := b
  exact ⟨⟨l.prod j, hl.prodMk hj, fun z => Prod.ext (el z) (ej z)⟩, Prod.ext p q,
    (good first).and ((good s).and ((good t).and (good r)))⟩

end QuasiScale
