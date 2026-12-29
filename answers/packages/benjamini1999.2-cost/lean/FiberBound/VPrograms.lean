module

public import FiberBound.VPoly
public import Mathlib.Data.Fintype.Sum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace LP

variable {A H : Type} [Fintype A] [Fintype H] (R : Site A H → Site A H → Prop)
variable (B : Window A)

abbrev ConeVars (B : Window A) (H : Type) := Option (Dir A × Mask B H)

def test (x : ConeVars B H → ℝ) : Prop :=
  potential R B (x none) (fun d s => x (some (d,s)))

lemma cone_poly : poly (test R B) := by
  have hscore (s : Mask B H) : affine (fun x : ConeVars B H → ℝ => score R (x none) s) := by
    unfold score
    exact (by simpa using constant (I := ConeVars B H) (edges R s) :
      affine (fun _ : ConeVars B H → ℝ => (edges R s:ℝ))).sub ((coord none).times _)
  have hsum (D : Finset (Dir A)) (f : Dir A → Mask B H) :
      affine (fun x : ConeVars B H → ℝ => ∑ i ∈ D, x (some (back i,f i))) := by
    exact affine_sum D (u := fun i x => x (some (back i,f i))) (fun _ => coord _)
  unfold test potential
  apply poly.and
  · apply poly_all
    intro d
    exact zero.le (coord _)
  apply poly.and
  · apply poly_all
    intro d
    apply poly_all
    intro s
    apply poly_all
    intro f
    apply poly_imp
    exact ((hscore s).add (hsum _ f)).le (coord _)
  · apply poly_all
    intro s
    apply poly_all
    intro f
    apply poly_imp
    exact ((hscore s).add (hsum _ f)).le zero

lemma rational_cone (hn : (finiteProgram R B).Nonempty)
    (hb : BddBelow (finiteProgram R B)) :
    ∃ (a : ℚ) (U : Dir A → Mask B H → ℚ),
      potential R B a (fun d s => U d s) ∧ IsLeast (finiteProgram R B) a := by
  obtain ⟨c,hc⟩ := hb
  let fill (t : ℝ) (U : Dir A → Mask B H → ℝ) :=
    fun v : ConeVars B H => match v with
    | none => t
    | some (d,s) => U d s
  obtain ⟨t,U,ht⟩ := hn
  obtain ⟨x,hx,hmin⟩ := (cone_poly R B).min none ⟨fill t U,ht⟩
    (c := c) (fun x h => hc (show x none ∈ finiteProgram R B from ⟨_,h⟩))
  refine ⟨x none,fun d s => x (some (d,s)),hx,⟨_,hx⟩,?_⟩
  rintro t ⟨U,h⟩
  exact hmin (fill t U) h

abbrev LawVars (B : Window A) (H : Type) :=
  Option (Tag B H ⊕ (A × Tag B H × Tag B H))

local instance : Fintype (LawVars B H) := by
  letI : Fintype (Tag B H) := inferInstance
  exact inferInstanceAs (Fintype (Option (Tag B H ⊕ (A × Tag B H × Tag B H))))

variable {B}

def weights {K : Type} (x : LawVars B H → K) (s : Tag B H) : K :=
  x (some (.inl s))

def pairs {K : Type} (x : LawVars B H → K) (a : A) (s t : Tag B H) : K :=
  x (some (.inr (a,s,t)))

def fill (w : Tag B H → ℝ) (p : A → Tag B H → Tag B H → ℝ) :
    LawVars B H → ℝ
  | none => -(∑ s, w s * reward R s)
  | some (.inl s) => w s
  | some (.inr (a,s,t)) => p a s t

variable (B)

def inspect (x : LawVars B H → ℝ) :=
  balanced (weights x) (pairs x) ∧ x none = -(∑ s, weights x s * reward R s)

lemma balanced_poly : poly (fun x : LawVars B H → ℝ => balanced (weights x) (pairs x)) := by
  have hw (s : Tag B H) : affine (fun x : LawVars B H → ℝ => weights x s) := coord _
  have hp (a : A) (s t : Tag B H) :
      affine (fun x : LawVars B H → ℝ => pairs x a s t) := coord _
  unfold balanced
  apply poly.and
  · apply poly_all
    exact fun s => zero.le (hw s)
  apply poly.and
  · exact (affine_sum _ (u := fun s x => weights x s) hw).eq one
  apply poly.and
  · apply poly_all
    intro a
    apply poly_all
    intro s
    apply poly_all
    exact fun t => zero.le (hp a s t)
  apply poly.and
  · apply poly_all
    intro a
    apply poly_all
    intro s
    apply poly_all
    intro t
    exact poly_imp _ ((hp a s t).eq zero)
  apply poly.and
  · apply poly_all
    intro a
    apply poly_all
    intro s
    exact (affine_sum _ (u := fun t x => pairs x a s t) (hp a s)).eq (hw s)
  · apply poly_all
    intro a
    apply poly_all
    intro t
    exact (affine_sum _ (u := fun s x => pairs x a s t) (fun s => hp a s t)).eq (hw t)

lemma law_poly : poly (inspect R B) := by
  unfold inspect
  apply (balanced_poly B).and
  exact (coord none).eq (affine_sum _ (u := fun s x => weights x s * reward R s)
    (fun _ => (coord _).times _)).neg


lemma rational_law (hn : (invariantProgram R B).Nonempty) :
    ∃ (b : ℚ) (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ),
      balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)) ∧
      (b:ℝ) = value R (B := B) (fun s => w s) ∧ IsGreatest (invariantProgram R B) b := by
  obtain ⟨_,w,p,hwp,_⟩ := hn
  let c := -(∑ s : Tag B H, (reward R s:ℝ))
  have hb (x) (h : inspect R B x) : c ≤ x none := by
    rw [h.2]
    apply neg_le_neg
    refine sum_le_sum fun s _ => mul_le_of_le_one_left (Nat.cast_nonneg _) ?_
    rw [← h.1.2.1]
    exact single_le_sum (f := weights x) (fun t _ => h.1.1 t) (mem_univ s)
  obtain ⟨x,hx,hm⟩ := (law_poly R B).min none ⟨fill R w p,hwp,rfl⟩ hb
  let b : ℚ := -x none / Fintype.card H
  have he : (b:ℝ) = value R (B := B) (weights (lift x)) := by
    unfold value
    have h := hx.2
    simp only [lift] at h
    simp only [b,Rat.cast_div,Rat.cast_neg,Rat.cast_natCast, h,neg_neg]
  refine ⟨b,weights x,pairs x,hx.1,he,⟨_,_,hx.1,he⟩,?_⟩
  rintro z ⟨u,j,h,rfl⟩
  rw [he,value,value]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hu := hm (fill R u j) ⟨h,rfl⟩
  rw [hx.2] at hu
  exact neg_le_neg_iff.mp hu

end LP

end Virtual

end FiberBound
