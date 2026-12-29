module

public import FiberBound.VPrograms
public import FiberBound.VMarginalDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace LP

variable {I : Type} [Fintype I] {p : (I → ℝ) → Prop}

lemma poly.closed (hp : poly p) : IsClosed {x | p x} := by
  obtain ⟨U,hU⟩ := hp
  simp only [← hU,valid,Set.ofPred_forall]
  refine isClosed_iInter fun l => isClosed_iInter fun _ => ?_
  refine isClosed_le continuous_const ?_
  unfold read
  exact continuous_const.add (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_apply _))

lemma poly.dense (hp : poly p) (k : I) {x : I → ℝ} (hx : p x) :
    x ∈ closure {y | ∃ z : I → ℚ, p (lift z) ∧ y = lift z} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  choose l hl hl' using fun i => exists_rat_btwn (sub_lt_self (x i) hε)
  choose u hu hu' using fun i => exists_rat_btwn (lt_add_of_pos_right (x i) hε)
  have hn : poly (fun y => p y ∧ ∀ i, (l i:ℝ) ≤ y i ∧ y i ≤ u i) :=
    hp.and (poly_all fun i => ((constant _).le (coord _)).and ((coord _).le (constant _)))
  obtain ⟨z,⟨hz,hb⟩,_⟩ := hn.min k (c := l k)
    ⟨x,hx,fun i => ⟨(hl' i).le,(hu i).le⟩⟩ (fun _ h => (h.2 k).1)
  refine ⟨lift z,⟨z,hz,rfl⟩,(dist_pi_lt_iff hε).mpr fun i => ?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(hb i).1,(hb i).2,hl i,hu' i]

lemma affine.scale {g : (I → ℝ) → ℝ} (hg : affine g) (r : ℚ) :
    affine (fun x => (r:ℝ) * g x) := by
  simpa using hg.mix zero r 0

end LP

namespace Marginal

open LP

variable {A H I : Type} [Fintype A] [Fintype H] {B : Window A}

local instance : Fintype (LawVars B H) := by
  letI : Fintype (Tag B H) := inferInstance
  exact inferInstanceAs (Fintype (Option (Tag B H ⊕ (A × Tag B H × Tag B H))))

def feasible (x : LawVars B H → ℝ) := balanced (weights x) (pairs x) ∧ x none = 0

lemma poly_feasible : poly (feasible (B := B) (H := H)) :=
  (balanced_poly B).and ((coord none).eq zero)

lemma compact_feasible : IsCompact {x : LawVars B H → ℝ | feasible x} := by
  refine (isCompact_Icc (a := 0) (b := 1)).of_isClosed_subset (poly_feasible.closed) ?_
  intro x hx
  have hw (s : Tag B H) : weights x s ≤ 1 := by
    rw [← hx.1.2.1]
    exact single_le_sum (f := weights x) (fun t _ => hx.1.1 t) (mem_univ _)
  have hp (a : A) (s t : Tag B H) : pairs x a s t ≤ 1 := by
    apply LE.le.trans _ (hw s)
    rw [← hx.1.2.2.2.2.1 a s]
    exact single_le_sum (f := pairs x a s) (fun t _ => hx.1.2.2.1 a s t) (mem_univ _)
  have h : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
    rintro (_|s|⟨a,s,t⟩)
    · simp [hx.2]
    · exact ⟨hx.1.1 s,hw s⟩
    · exact ⟨hx.1.2.2.1 a s t,hp a s t⟩
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

def output (T : H → I → Slot B H) (x : LawVars B H → ℝ) := readout T (weights x)

lemma continuous_output (T : H → I → Slot B H) : Continuous (output T) :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ =>
    (continuous_apply _).mul continuous_const

lemma as_image (T : H → I → Slot B H) :
    program T = output T '' {x | feasible x} := by
  ext d
  constructor
  · rintro ⟨w,p,h,rfl⟩
    let x : LawVars B H → ℝ := fun i => match i with
      | none => 0
      | some (.inl s) => w s
      | some (.inr (a,s,t)) => p a s t
    exact ⟨x,⟨h,rfl⟩,rfl⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨_,_,h.1,rfl⟩

lemma compact (T : H → I → Slot B H) : IsCompact (program T) := by
  rw [as_image]
  exact compact_feasible.image (continuous_output _)


lemma dense_projection (T : H → I → Slot B H) {D : Set (Shape I → ℝ)}
    (h : ∀ (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ),
      balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)) →
      readout T (fun s => w s) ∈ closure D) :
    program T ⊆ closure D := by
  rw [as_image]
  rintro _ ⟨x,hx,rfl⟩
  have hp := poly_feasible.dense none (x := x) hx
  have hs : {y | ∃ z : LawVars B H → ℚ, feasible (lift z) ∧ y = lift z} ⊆
      output T ⁻¹' closure D := by
    rintro _ ⟨z,hz,rfl⟩
    exact h (weights z) (pairs z) hz.1
  exact closure_minimal hs (isClosed_closure.preimage (continuous_output T)) hp

variable [Fintype I]

def test (c : Shape I → ℚ) (d : Shape I → ℝ) : ℝ :=
  ∑ o, (c o:ℝ) * d o

lemma continuous_test (c : Shape I → ℚ) : Continuous (test c) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)

lemma affine_test (T : H → I → Slot B H) (c : Shape I → ℚ) :
    affine (fun x => test c (output T x)) := by
  unfold test output readout
  apply affine_sum
  intro o
  apply affine.scale
  apply affine_sum
  intro s
  simpa only [weights,mul_comm] using (coord (I := LawVars B H) (some (.inl s))).scale (weight T s o)

lemma rat_max (T : H → I → Slot B H) (c : Shape I → ℚ)
    (hn : (program T).Nonempty) :
    ∃ (b : ℚ) (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ),
      balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)) ∧
      (b:ℝ) = test c (readout T (fun s => w s)) ∧
      IsGreatest (payoffs c (program T)) b := by
  let check := fun x : LawVars B H → ℝ =>
    balanced (weights x) (pairs x) ∧ x none = -test c (output T x)
  have hp : poly check := (balanced_poly B).and ((coord none).eq (affine_test T c).neg)
  have ext (d : Shape I → ℝ) (hd : d ∈ program T) : ∃ x, check x ∧ output T x = d := by
    obtain ⟨w,p,h,rfl⟩ := hd
    let x : LawVars B H → ℝ := fun i => match i with
      | none => -test c (readout T w)
      | some (.inl s) => w s
      | some (.inr (a,s,t)) => p a s t
    exact ⟨x,⟨h,rfl⟩,rfl⟩
  obtain ⟨d,hd⟩ := hn
  obtain ⟨x,hx,_⟩ := ext d hd
  obtain ⟨z,hz⟩ := ((compact T).image (continuous_test c)).bddAbove
  have hb (x) (hx : check x) : -z ≤ x none := by
    rw [hx.2]
    exact neg_le_neg (hz ⟨output T x,⟨_,_,hx.1,rfl⟩,rfl⟩)
  obtain ⟨q,hq,hq'⟩ := hp.min none ⟨x,hx⟩ hb
  have he : ((-q none:ℚ):ℝ) = test c (output T (lift q)) := by
    rw [Rat.cast_neg,neg_eq_iff_eq_neg]
    exact hq.2
  refine ⟨-q none,weights q,pairs q,hq.1,he,⟨_,⟨_,_,hq.1,rfl⟩,he.symm⟩,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  obtain ⟨y,hy,rfl⟩ := ext d hd
  have ht := hq' y hy
  rw [hy.2] at ht
  rw [Rat.cast_neg]
  exact le_neg.mpr ht


lemma closure_sup (c : Shape I → ℚ) {D : Set (Shape I → ℝ)} {b : ℝ}
    (hb : IsGreatest (payoffs c (closure D)) b) :
    IsLUB (payoffs c D) b := by
  refine ⟨fun _ ⟨d,hd,h⟩ => hb.2 ⟨d,subset_closure hd,h⟩,?_⟩
  intro z hz
  have hh : D ⊆ {d | test c d ≤ z} := fun d hd => hz ⟨d,hd,rfl⟩
  obtain ⟨d,hd,rfl⟩ := hb.1
  exact closure_minimal hh (isClosed_le (continuous_test _) continuous_const) hd

end Marginal

end Virtual

end FiberBound
