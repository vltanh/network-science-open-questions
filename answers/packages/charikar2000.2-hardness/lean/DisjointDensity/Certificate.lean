module

public import DisjointDensity.Hyperplane

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

namespace Check

structure Poly where
  a : ℕ
  b : ℕ
  c : ℕ

def val (p : Poly) (r : ℝ) := p.a * r^2 + p.b * r + p.c

def shrink (p : Poly) (w d : ℕ) : Poly :=
  ⟨10 * w * p.a / d, 10 * w * p.b / d, 10 * w * p.c / d⟩

def high (u v : ℕ) : Poly := ⟨22 * v^2 * (u^2+v^2), 7 * v^4, 0⟩

def falling (u v : ℕ) : Poly := ⟨0, u^2 * (22*u^2 + 15*v^2), 7*u^2*(u^2+v^2)⟩

def flat (u v : ℕ) : Poly := ⟨0, 22*u^2*(u^2+v^2), 0⟩

def divisor (u v : ℕ) := 44*u*v*(u^2+v^2)

def minor (l h : ℕ) (b : Bias) : Poly :=
  let (u,v,w) := b
  let d := divisor u v
  if u = 0 ∨ v = 0 then ⟨0,0,0⟩ else
  if 0 < h ∧ h*v^2 ≤ 10000*u^2 then shrink (high u v) w d else
  if l*v^2 < 10000*u^2 then ⟨0,0,0⟩ else
  if l*v^2 < 10000*(u^2+v^2) then shrink (falling u v) w d
  else shrink (flat u v) w d

def total (l h : ℕ) : List Bias → Poly
  | [] => ⟨0,0,0⟩
  | b::bs =>
    let p := minor l h b
    let q := total l h bs
    ⟨p.a+q.a, p.b+q.b, p.c+q.c⟩

def goal := 10200200

def tests (p : Poly) (l h : ℕ) : Prop :=
  goal ≤ p.b ∨ (goal-p.b)^2 ≤ 4*p.a*p.c ∨
  (l < h ∧
    goal*l*10000 ≤ p.a*l^2 + p.b*l*10000 + p.c*10000^2 ∧
    goal*h*10000 ≤ p.a*h^2 + p.b*h*10000 + p.c*10000^2 ∧
    goal*(l+h)*10000 ≤ 2*p.a*l*h + p.b*(l+h)*10000 + 2*p.c*10000^2)

instance (p : Poly) (l h : ℕ) : Decidable (tests p l h) := by unfold tests; infer_instance

def mesh := [12100,14400,15103,16900,16945,19600,20000,22500,24400,25600,26900,
  28900,29600,32400,32500,36100,40000,46100,50000]

def valid (l h : ℕ) : Bool := decide (tests (total l h biases) l h)

def cover (l : ℕ) : List ℕ → Bool
  | [] => valid l 0
  | h::rest => valid l h && cover h rest

theorem verified : cover 10000 mesh = true := by decide +kernel

theorem high_eq (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (r : ℝ)
    (hr : r ≤ ((u:ℝ)/v)^2) :
    val (high u v) r = (divisor u v : ℝ) * r * scoreCurve (u/v) r := by
  simp only [scoreCurve, hr, ↓reduceIte, val, high, divisor]
  push_cast
  field_simp
  ring

theorem curve_right (x r : ℝ) (hx : 0 < x) (hr : x^2 ≤ r) :
    scoreCurve x r =
      max (x/2) (x/2 - 7/(44*(x+1/x)) + 7/(44*(x+1/x)) * (1+x^2) / r) := by
  simp only [scoreCurve]
  split
  · next h =>
    obtain rfl := le_antisymm h hr
    have hpos : 0 ≤ 7/(44*(x+1/x))/x^2 := by positivity
    have he : x/2 - 7/(44*(x+1/x)) + 7/(44*(x+1/x)) * (1+x^2) / x^2 =
        x/2 + 7/(44*(x+1/x))/x^2 := by field_simp; ring
    rw [he, max_eq_right (le_add_of_nonneg_right hpos)]
    field_simp
  · rfl

theorem low_le (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (r : ℝ) (hr : ((u:ℝ)/v)^2 ≤ r) :
    val (falling u v) r ≤ (divisor u v : ℝ) * r * scoreCurve (u/v) r ∧
    val (flat u v) r ≤ (divisor u v : ℝ) * r * scoreCurve (u/v) r := by
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hd : 0 < (divisor u v : ℝ) := by unfold divisor; positivity
  rw [curve_right _ _ (by positivity) hr, mul_max_of_nonneg _ _ (by positivity)]
  constructor
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    simp only [val, falling, divisor]
    push_cast
    field_simp
    ring
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    simp only [val, flat, divisor]
    push_cast
    field_simp
    ring

theorem shrink_le (p : Poly) (d w : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (d : ℝ) * val (shrink p w d) r ≤ 10 * w * val p r := by
  have hu (a : ℕ) : (d : ℝ) * (↑(10 * w * a / d) : ℝ) ≤ 10 * w * a := by
    exact_mod_cast Nat.mul_div_le (10 * w * a) d
  unfold val shrink
  dsimp only
  linarith only [mul_le_mul_of_nonneg_right (hu p.a) (sq_nonneg r),
    mul_le_mul_of_nonneg_right (hu p.b) hr, hu p.c]


theorem minor_le (l h : ℕ) (r : ℝ) (hr : 1 ≤ r) (hl : (l : ℝ) ≤ 10000*r)
    (hh : h = 0 ∨ 10000*r ≤ (h:ℝ)) (u v w : ℕ) :
    val (minor l h (u,v,w)) r ≤ 10 * w * r * scoreCurve (u/v) r := by
  have hr' : 0 < r := by linarith
  have hn : val ⟨0,0,0⟩ r ≤ 10 * w * r * scoreCurve (u/v) r := by
    simp only [val, Nat.cast_zero, zero_mul, add_zero, scoreCurve]
    split
    · positivity
    · exact mul_nonneg (by positivity) (le_max_of_le_left (by positivity))
  dsimp only [minor]
  split
  · exact hn
  next hz =>
    push Not at hz
    have hu : 0 < u := Nat.pos_of_ne_zero hz.1
    have hv : 0 < v := Nat.pos_of_ne_zero hz.2
    have hd : (0:ℝ) < divisor u v := by unfold divisor; positivity
    have hdiv (p : Poly) (hle : val p r ≤ (divisor u v : ℝ) * r * scoreCurve (u/v) r) :
        val (shrink p w (divisor u v)) r ≤ 10 * w * r * scoreCurve (u/v) r := by
      apply le_of_mul_le_mul_left _ hd
      refine (shrink_le _ _ _ _ hr'.le).trans ?_
      linarith only [mul_le_mul_of_nonneg_left hle (show (0:ℝ) ≤ 10 * w by positivity)]
    split
    · next cond =>
      have hupper : 10000 * r ≤ (h:ℝ) := hh.resolve_left (Nat.ne_of_gt cond.1)
      have hb : (h:ℝ) * v^2 ≤ 10000 * (u:ℝ)^2 := by exact_mod_cast cond.2
      apply hdiv
      apply le_of_eq
      apply high_eq _ _ hu hv
      rw [div_pow, le_div_iff₀ (by positivity)]
      linarith only [hb, mul_le_mul_of_nonneg_right hupper (sq_nonneg (v:ℝ))]
    split
    · exact hn
    next cond =>
      have hb : 10000 * (u:ℝ)^2 ≤ (l:ℝ) * v^2 := by exact_mod_cast not_lt.mp cond
      have hsq : ((u:ℝ)/v)^2 ≤ r := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        linarith only [hb, mul_le_mul_of_nonneg_right hl (sq_nonneg (v:ℝ))]
      have low := low_le u v hu hv r hsq
      split
      · exact hdiv _ low.1
      · exact hdiv _ low.2

theorem total_le (l h : ℕ) (r : ℝ) (hr : 1 ≤ r) (hl : (l : ℝ) ≤ 10000*r)
    (hh : h = 0 ∨ 10000*r ≤ (h:ℝ)) (bs : List Bias) :
    val (total l h bs) r ≤ 10 * r * (bs.map fun (u,v,w) => (w:ℝ) * scoreCurve (u/v) r).sum := by
  induction bs with
  | nil => simp [total, val]
  | cons b bs ih =>
    obtain ⟨u,v,w⟩ := b
    have hm := minor_le l h r hr hl hh u v w
    simp only [total, List.map_cons, List.sum_cons, val, Nat.cast_add] at ih hm ⊢
    linarith only [hm, ih]


theorem bernstein (a b c l h x : ℝ) (hl : l ≤ x) (hh : x ≤ h) (hlh : l < h)
    (p : 0 ≤ a*l^2 + b*l + c) (q : 0 ≤ a*h^2 + b*h + c)
    (m : 0 ≤ 2*a*l*h + b*(l+h) + 2*c) : 0 ≤ a*x^2 + b*x + c := by
  have hd : 0 < (h-l)^2 := sq_pos_of_pos (by linarith)
  apply nonneg_of_mul_nonneg_right _ hd
  linarith only [mul_nonneg p (sq_nonneg (h-x)), mul_nonneg q (sq_nonneg (x-l)),
    mul_nonneg m (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh))]

theorem tests_le (l h : ℕ) (r : ℝ) (hr : 1 ≤ r) (hl : (l : ℝ) ≤ 10000*r)
    (hh : h = 0 ∨ 10000*r ≤ (h:ℝ)) (p : Poly) (ht : tests p l h) :
    goal * r ≤ val p r := by
  have hr' : 0 < r := by linarith
  dsimp only [val]
  by_cases hb : goal ≤ p.b
  · have hb' : (goal:ℝ) ≤ p.b := by exact_mod_cast hb
    linarith only [mul_le_mul_of_nonneg_right hb' hr'.le, Nat.cast_nonneg (α := ℝ) p.c,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) p.a) (sq_nonneg r)]
  rcases ht with hm | hm | ⟨hh',pₗ,pₕ,m⟩
  · contradiction
  · have hm' : ((goal:ℝ) - p.b)^2 ≤ 4 * (p.a:ℝ) * p.c := by
      rw [← Nat.cast_sub (not_le.mp hb).le]
      exact_mod_cast hm
    have hle : ((goal:ℝ) - p.b)*r ≤ (p.a:ℝ)*r^2 + p.c := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_right hm' (sq_nonneg r),
        sq_nonneg ((p.a:ℝ) * r^2 - p.c)]
    linarith
  · have hh'' := hh.resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt hh'))
    have hh₀ : (l:ℝ) < h := by exact_mod_cast hh'
    have el : (goal:ℝ)*l*10000 ≤ (p.a:ℝ)*l^2 + (p.b:ℝ)*l*10000 + (p.c:ℝ)*10000^2 := by
      exact_mod_cast pₗ
    have eh : (goal:ℝ)*h*10000 ≤ (p.a:ℝ)*h^2 + (p.b:ℝ)*h*10000 + (p.c:ℝ)*10000^2 := by
      exact_mod_cast pₕ
    have em : (goal:ℝ)*(l+h:ℝ)*10000 ≤ 2*(p.a:ℝ)*l*h + (p.b:ℝ)*(l+h:ℝ)*10000 +
        2*(p.c:ℝ)*10000^2 := by exact_mod_cast m
    have hq := bernstein p.a ((p.b-goal:ℝ)*10000) (p.c*10000^2) l h (10000*r)
      hl hh'' hh₀ (by linarith only [el]) (by linarith only [eh]) (by linarith only [em])
    linarith only [hq]

theorem cover_le (l : ℕ) (ls : List ℕ) (r : ℝ) (hr : 1 ≤ r) (hl : (l : ℝ) ≤ 10000*r)
    (hc : cover l ls = true) :
    goal * r ≤ 10 * r * (biases.map fun (u,v,w) => (w:ℝ) * scoreCurve (u/v) r).sum := by
  have finish {a b : ℕ} (ha : (a : ℝ) ≤ 10000*r) (hb : b = 0 ∨ 10000*r ≤ (b:ℝ))
      (hv : valid a b = true) := (tests_le a b r hr ha hb (total a b biases)
        (of_decide_eq_true hv)).trans (total_le a b r hr ha hb biases)
  induction ls generalizing l with
  | nil => exact finish hl (.inl rfl) hc
  | cons h ls ih =>
    rw [cover, Bool.and_eq_true] at hc
    rcases le_total (10000*r) (h:ℝ) with hh | hh
    · exact finish hl (.inr hh) hc.1
    · exact ih h hh hc.2

end Check

/-- Exact lower bound for the bias distribution. See `lem:certificate`. -/
theorem certificate (R : ℝ) (hR : 1 ≤ R) : 51001/100000 ≤ mixture R := by
  have h := Check.cover_le 10000 Check.mesh R hR (by push_cast; linarith) Check.verified
  norm_num [Check.goal] at h
  unfold mixture
  apply le_of_mul_le_mul_left _ (show 0 < R by linarith)
  linarith only [h]

end DisjointDensity
