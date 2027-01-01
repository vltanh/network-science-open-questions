module

public import ReceiverTest.Geometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Score

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev State := Bool × Bool
abbrev Effects (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)
abbrev E (n : ℕ) := EuclideanSpace ℝ (Pair n × State)

variable {n : ℕ}

/-- Rowwise parameter bounds with density `q`. -/
def regular (x : Fin n → ℝ) (b c C q : ℝ) : Prop :=
  0 < c ∧ 1 ≤ C ∧ 0 < q ∧ q ≤ C ∧ c ≤ b ∧ b ≤ C ∧ ∀ i, c*q ≤ x i ∧ x i ≤ C*q

def K (c C : ℝ) := 4 * (C + 1/c) * (1 + 2*C^2 + C^5)

def weight (x : Fin n → ℝ) (b : ℝ) (e : Pair n) (s : State) :=
  dyadWeight (x e.val.1) (x e.val.2) b s.1 s.2

def draw (A : Digraph n) (e : Pair n) : State :=
  (A e.val.1 e.val.2, A e.val.2 e.val.1)

def value (x : Fin n → ℝ) (b : ℝ) (w : Effects n) (e : Pair n) (s : State) :=
  let i := e.val.1
  let j := e.val.2
  ((if s.1 then 1 else 0) - arcProb (x i) (x j) b) * (w.1 i + w.2 j) +
    ((if s.2 then 1 else 0) - arcProb (x j) (x i) b) * (w.1 j + w.2 i)

/-- The joint dyad law realizes the covariance form as a squared Euclidean norm. -/
def design (x : Fin n → ℝ) (b : ℝ) : Effects n →ₗ[ℝ] E n where
  toFun w := WithLp.toLp 2 fun z =>
    Real.sqrt (weight x b z.1 z.2) * value x b w z.1 z.2
  map_add' u v := by
    ext z
    simp only [PiLp.add_apply, value, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' a u := by
    ext z
    simp only [PiLp.smul_apply, value, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

variable {x : Fin n → ℝ} {b c C q : ℝ}

lemma regular.pos (hr : regular x b c C q) (i : Fin n) : 0 < x i :=
  (mul_pos hr.1 hr.2.2.1).trans_le (hr.2.2.2.2.2.2 i).1

lemma regular.bpos (hr : regular x b c C q) : 0 < b :=
  hr.1.trans_le hr.2.2.2.2.1

lemma regular.K_pos (hr : regular x b c C q) : 0 < K c C := by
  have hc := hr.1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hr.2.1
  unfold K
  positivity

lemma regular.weight_pos (hr : regular x b c C q) (e : Pair n) (s : State) :
    0 < weight x b e s := by
  have hb := hr.bpos
  have hi := hr.pos e.val.1
  have hj := hr.pos e.val.2
  unfold weight dyadWeight
  split_ifs <;> positivity

private lemma upper_sum (f : Fin n → Fin n → ℝ) :
    ∑ e : Pair n, f e.val.1 e.val.2 =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
  let p := fun z : Fin n × Fin n => z.1 < z.2
  have h : ∀ z, z ∈ univ.filter p ↔ p z := by simp
  rw [← sum_subtype (univ.filter p) h (fun z => f z.1 z.2), sum_filter,
    Fintype.sum_prod_type]

lemma pair_sum (f : Fin n → Fin n → ℝ) :
    ∑ e : Pair n, (f e.val.1 e.val.2 + f e.val.2 e.val.1) = off f := by
  rw [sum_add_distrib, upper_sum f, upper_sum (fun i j => f j i),
    sum_comm (s := univ) (t := univ) (f := fun i j => if i < j then f j i else 0)]
  unfold off
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.not_gt, h.ne']

lemma norm_design_sum (hr : regular x b c C q) (w : Effects n) :
    ‖design x b w‖^2 = ∑ e, ∑ s, weight x b e s * (value x b w e s)^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => sum_congr rfl fun s _ => ?_
  change ‖Real.sqrt (weight x b e s) * value x b w e s‖^2 = _
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hr.weight_pos e s).le]

lemma regular.weight_sum (hr : regular x b c C q) (e : Pair n) :
    ∑ s, weight x b e s = 1 := by
  have hi := hr.pos e.val.1
  have hj := hr.pos e.val.2
  have hb := hr.bpos
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, dyadWeight, Bool.false_eq_true,
    ↓reduceIte]
  field_simp
  ring

lemma weight_first (x : Fin n → ℝ) (b : ℝ) (e : Pair n) :
    weight x b e (true,true) + weight x b e (true,false) =
      arcProb (x e.val.1) (x e.val.2) b := by
  simp only [weight, dyadWeight, arcProb, Bool.false_eq_true, ↓reduceIte, ← add_div]
  ring

lemma weight_second (x : Fin n → ℝ) (b : ℝ) (e : Pair n) :
    weight x b e (true,true) + weight x b e (false,true) =
      arcProb (x e.val.2) (x e.val.1) b := by
  simp only [weight, dyadWeight, arcProb, Bool.false_eq_true, ↓reduceIte, ← add_div]
  ring

private lemma centered_moments (r s t u p p' a a' : ℝ)
    (h : r+s + (t+u) = 1) (hp : r+s=p) (hp' : r+t=p') :
    let z := fun i j : ℝ => (i-p)*a + (j-p')*a'
    (r*z 1 1 + s*z 1 0 + (t*z 0 1 + u*z 0 0) = 0) ∧
      (r*(z 1 1)^2 + s*(z 1 0)^2 + (t*(z 0 1)^2 + u*(z 0 0)^2) =
        p*a^2 + p'*a'^2 + 2*r*a*a' - (p*a + p'*a')^2) := by
  dsimp
  constructor
  · linear_combination - (p*a+p'*a') * h + a * hp + a' * hp'
  · linear_combination (p*a+p'*a')^2 * h + (a^2-2*a*(p*a+p'*a')) * hp +
      (a'^2-2*a'*(p*a+p'*a')) * hp'

lemma value_moments (hr : regular x b c C q) (w : Effects n) (e : Pair n) :
    (∑ s, weight x b e s * value x b w e s = 0) ∧
    ∑ s, weight x b e s * (value x b w e s)^2 =
      let i := e.val.1
      let j := e.val.2
      let a := w.1 i + w.2 j
      let a' := w.1 j + w.2 i
      let p := arcProb (x i) (x j) b
      let p' := arcProb (x j) (x i) b
      p*a^2 + p'*a'^2 + 2*weight x b e (true,true)*a*a' - (p*a+p'*a')^2 := by
  have h := hr.weight_sum e
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h ⊢
  exact centered_moments _ _ _ _ _ _ (w.1 e.val.1 + w.2 e.val.2)
    (w.1 e.val.2 + w.2 e.val.1) h (weight_first x b e) (weight_second x b e)

lemma norm_design_sq (hr : regular x b c C q) (w : Effects n) :
    ‖design x b w‖^2 =
      let h := fun i j => w.1 i + w.2 j
      let p := fun i j => arcProb (x i) (x j) b
      off (fun i j =>
        let m := b*x i*x j / (1+x i+x j+b*x i*x j)
        p i j * (h i j)^2 + p j i * (h j i)^2 + 2*m*h i j*h j i -
          (p i j*h i j+p j i*h j i)^2) / 2 := by
  let z := fun i j : Fin n =>
    let a := w.1 i + w.2 j
    let a' := w.1 j + w.2 i
    let p := arcProb (x i) (x j) b
    let p' := arcProb (x j) (x i) b
    p*a^2 + p'*a'^2 + 2*(b*x i*x j / (1+x i+x j+b*x i*x j))*a*a' - (p*a+p'*a')^2
  have hz (i j : Fin n) : z i j = z j i := by
    dsimp [z]
    ring
  change ‖design x b w‖^2 = off z / 2
  rw [norm_design_sum hr, ← pair_sum z, sum_div]
  refine sum_congr rfl fun e _ => ?_
  rw [← hz e.val.1 e.val.2, add_self_div_two]
  exact (value_moments hr w e).2

def atom (x : Fin n → ℝ) (b : ℝ) (e : Pair n) (s : State) : E n :=
  EuclideanSpace.single (e,s) (1 / Real.sqrt (weight x b e s))

def eta (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) :=
  ∑ e, atom x b e (draw A e)

lemma atom_inner_design (hr : regular x b c C q) (e : Pair n) (s : State) (w : Effects n) :
    ⟪atom x b e s,design x b w⟫ = value x b w e s := by
  rw [atom, EuclideanSpace.inner_single_left, conj_trivial]
  change 1 / Real.sqrt (weight x b e s) * (Real.sqrt (weight x b e s) * value x b w e s) = _
  have h := Real.sqrt_pos.mpr (hr.weight_pos e s)
  field_simp

lemma eta_inner_design (hr : regular x b c C q) (A : Digraph n) (w : Effects n) :
    ⟪eta x b A,design x b w⟫ = off (fun i j => centeredArc x b A i j * (w.1 i + w.2 j)) := by
  rw [eta, sum_inner, ← pair_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [atom_inner_design hr]
  simp [value, draw, centeredArc, arc, e.property.ne, e.property.ne']
  rfl

lemma quadraticLog_eq (hr : regular x b c C q) (A : Digraph n) (w : Effects n) :
    quadraticLog x b A w.1 w.2 = 2 * ⟪eta x b A,design x b w⟫ - ‖design x b w‖^2 := by
  rw [eta_inner_design hr, norm_design_sq hr]
  rfl

end Score
end ReceiverTest
