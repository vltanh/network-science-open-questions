module

public import RangeTail.Bridge
public import RangeTail.Scales

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace RangeTail

/-- Data for a clipped prediction at lag u. -/
structure Forecast (V Ω : Type) where
  X : ℕ → Ω → V
  π : V → ℝ
  P : V → V → ℝ
  R : ℕ → Prop
  u : ℕ
  β : ℝ

namespace Forecast

variable {V Ω : Type} [Fintype V] (s : Forecast V Ω)

/-- A restart inside the double lag window calls for the stationary prediction. -/
def raw (i : ℕ) (ω : Ω) (v : V) : ℝ :=
  if 2*s.u ≤ i ∧ Clear s.R (i-2*s.u) i
  then kernel s.P s.u (s.X (i-s.u) ω) v else s.π v

def keep (i : ℕ) (ω : Ω) (v : V) : Prop := 2*s.u ≤ i ∧ s.raw i ω v ≤ s.β

def p (ω : Ω) (v : V) (i : ℕ) : ℝ := if s.keep i ω v then s.raw i ω v else 0

def y (ω : Ω) (v : V) (i : ℕ) : ℕ := retained s.X s.keep ω v i

def row (ω : Ω) (i : ℕ) : Option (Option V) :=
  if 2*s.u ≤ i then
    if Clear s.R (i-2*s.u) i then some (some (s.X (i-s.u) ω)) else some none
  else none

def table : Option (Option V) → V → ℝ
  | none, _ => 0
  | some none, v => if s.π v ≤ s.β then s.π v else 0
  | some (some x), v => if kernel s.P s.u x v ≤ s.β then kernel s.P s.u x v else 0

lemma row_eq (ω : Ω) (i : ℕ) (v : V) : s.table (s.row ω i) v = s.p ω v i := by
  by_cases hi : 2*s.u ≤ i
  · by_cases hr : Clear s.R (i-2*s.u) i <;> simp [row, table, p, keep, raw, hi, hr]
  · simp [row, table, p, keep, hi]

lemma known_raw (i : ℕ) (v : V) : Known s.X (i+1) (fun ω => s.raw i ω v) := by
  intro ω η he
  simp only [raw, he (i-s.u) (by omega)]

lemma known_p (i : ℕ) (v : V) : Known s.X (i+1) (fun ω => s.p ω v i) := by
  intro ω η he
  have hu : s.keep i ω v ↔ s.keep i η v := by simp only [keep, s.known_raw i v ω η he]
  by_cases h : s.keep i η v <;> simp [p, hu, h, s.known_raw i v ω η he]

lemma known_y (i : ℕ) (v : V) : Known s.X (i+1) (fun ω => s.y ω v i) := by
  intro ω η he
  have hu : s.keep i ω v ↔ s.keep i η v := by simp only [keep, s.known_raw i v ω η he]
  by_cases h : s.keep i η v <;> simp [y, retained, hu, h, he i (by omega)]

variable [Fintype Ω] {μ : Ω → ℝ} {m : ℕ}

lemma table_nonneg (h : Walk μ s.X m s.π s.P s.R) (r : Option (Option V)) (v : V) :
    0 ≤ s.table r v := by
  rcases r with _ | (_ | x)
  · simp [table]
  · simp only [table]; split; exact h.stationaryLaw.nonneg v; simp
  · simp only [table]; split; exact (h.kernel_law s.u x).nonneg v; simp

lemma raw_law (h : Walk μ s.X m s.π s.P s.R) (i : ℕ) (ω : Ω) : Law (s.raw i ω) := by
  by_cases ht : 2*s.u ≤ i ∧ Clear s.R (i-2*s.u) i
  · simpa [show s.raw i ω = kernel s.P s.u (s.X (i-s.u) ω) by ext v; simp [raw,ht]] using
      h.kernel_law s.u (s.X (i-s.u) ω)
  · simpa [show s.raw i ω = s.π by ext v; simp [raw,ht]] using h.stationaryLaw

lemma p_bounds (h : Walk μ s.X m s.π s.P s.R) (hb : 0 ≤ s.β)
    (i : ℕ) (ω : Ω) (v : V) : 0 ≤ s.p ω v i ∧ s.p ω v i ≤ s.β := by
  unfold p
  split
  · rename_i h'
    exact ⟨(s.raw_law h i ω).nonneg v,h'.2⟩
  · exact ⟨le_rfl,hb⟩

lemma p_sum (h : Walk μ s.X m s.π s.P s.R) (i : ℕ) (ω : Ω) :
    ∑ v, s.p ω v i ≤ 1 := by
  apply le_trans _ (s.raw_law h i ω).total.le
  refine sum_le_sum fun v _ => ?_
  unfold p
  split
  · exact le_rfl
  · exact (s.raw_law h i ω).nonneg v

omit [Fintype Ω] in
lemma y_sum (i : ℕ) (ω : Ω) : ∑ v, (s.y ω v i : ℝ) ≤ 1 := by
  rw [← sum_hit_real (s.X i ω)]
  exact sum_le_sum fun v _ => Nat.cast_le.mpr (retained_le s.X s.keep ω v i)

private lemma raw_cut (h : Walk μ s.X m s.π s.P s.R) (hu : 0 < s.u)
    {i : ℕ} (hi : i < m) (hl : 2*s.u ≤ i) :
    ∃ j, i+1-2*s.u ≤ j ∧ j ≤ i ∧
      (∀ t ≤ i, ∀ v, Known s.X j (fun ω => s.raw t ω v)) ∧
      ∀ (f : Ω → ℝ), Known s.X j f → ∀ v,
        ∑ ω, μ ω * f ω * (hit (s.X i ω) v : ℝ) = ∑ ω, μ ω * f ω * s.raw i ω v := by
  by_cases hc : Clear s.R (i - 2*s.u) i
  · refine ⟨i-s.u+1,by omega,by omega,?_,?_⟩
    · intro t ht v ω η he
      simp only [raw, he (t-s.u) (by omega)]
    · intro f hf v
      have ht : i - s.u + s.u = i := by omega
      have hm := h.predict (i-s.u) s.u (by omega)
        (fun r hr hr' => hc r (by omega) (by omega)) f hf v
      simpa [raw,hl,hc,ht] using hm
  · obtain ⟨r,hr,hri,hR⟩ : ∃ r, i - 2*s.u < r ∧ r ≤ i ∧ s.R r := by
      unfold Clear at hc
      push Not at hc
      exact hc
    refine ⟨r,by omega,hri,?_,?_⟩
    · intro t ht v
      rcases lt_or_ge t r with htr | htr
      · exact (s.known_raw t v).mono htr
      · have hc' : ¬ Clear s.R (t-2*s.u) t :=
          fun hh => hh r (by omega) htr hR
        intro ω η _
        simp [raw,hc']
    · intro f hf v
      simpa [raw,hc, sum_mul] using h.restart (Or.inr hR) f hf hri hi v

/-- The past predictions are visible at a cut which still centers the current error. -/
lemma cut (h : Walk μ s.X m s.π s.P s.R) (hu : 0 < s.u) {i : ℕ} (hi : i < m) :
    ∃ j, i+1-2*s.u ≤ j ∧ j ≤ i ∧
      (∀ t ≤ i, ∀ v, Known s.X j (fun ω => s.p ω v t)) ∧
      ∀ (f : Ω → ℝ), Known s.X j f → ∀ v,
        ∑ ω, μ ω * f ω * ((s.y ω v i : ℝ) - s.p ω v i) = 0 := by
  by_cases hl : 2*s.u ≤ i
  · obtain ⟨j,hj,hji,hk,hm⟩ := s.raw_cut h hu hi hl
    have hkeep (t : ℕ) (ht : t ≤ i) (v : V) : Known s.X j (fun ω => s.keep t ω v) := by
      intro ω η he
      simp only [keep, hk t ht v ω η he]
    refine ⟨j,hj,hji,?_,?_⟩
    · intro t ht v ω η he
      simp only [p, hkeep t ht v ω η he, hk t ht v ω η he]
    · intro f hf v
      let g (ω : Ω) := if s.keep i ω v then f ω else 0
      have hg : Known s.X j g := by
        intro ω η he
        simp only [g,hkeep i le_rfl v ω η he,hf ω η he]
      have h1 := hm g hg v
      rw [← sub_eq_zero, ← sum_sub_distrib] at h1
      apply Eq.trans _ h1
      refine sum_congr rfl fun ω _ => ?_
      by_cases hw : s.keep i ω v <;> simp [g,y,p,retained,hw,mul_sub]
  · refine ⟨i,by omega,le_rfl,?_,?_⟩
    · intro t ht v ω η _
      have h' : ¬ 2*s.u ≤ t := by omega
      simp [p,keep,h']
    · intro f hf v
      simp [y,p,retained,keep,hl]

lemma reverse_raw (h : Walk μ s.X m s.π s.P s.R) {i : ℕ} (hi : i < m)
    (hl : 2*s.u ≤ i) (f : Ω → ℝ) (hf : Future s.X m i f) (v : V) :
    ∑ ω, μ ω * f ω * (hit (s.X (i-2*s.u) ω) v : ℝ) =
      ∑ ω, μ ω * f ω * s.raw i ω v := by
  by_cases hc : Clear s.R (i - 2*s.u) i
  · have ht : i - 2*s.u + s.u = i - s.u := by omega
    have he := h.reverse_predict (i-2*s.u) s.u (by omega)
      (fun r hr hr' => hc r hr (by omega)) f (hf.mono (by omega)) v
    simpa [raw,hl,hc,ht] using he
  · obtain ⟨r,hr,hri,hR⟩ : ∃ r, i - 2*s.u < r ∧ r ≤ i ∧ s.R r := by
      unfold Clear at hc
      push Not at hc
      exact hc
    simpa [raw,hc] using h.reverse_restart hr hR hri hi f hf v

/-- Given the suffix, raw prediction mass at the observation is the return probability
from a second lag in the past. See `lem:reverse`. -/
lemma reverse_identity (h : Walk μ s.X m s.π s.P s.R) {i : ℕ} (hi : i < m)
    (hl : 2*s.u ≤ i) (f : Ω → ℝ) (hf : Future s.X m i f) :
    ∑ ω, μ ω * f ω * (hit (s.X i ω) (s.X (i-2*s.u) ω) : ℝ) =
      ∑ ω, μ ω * f ω * s.raw i ω (s.X i ω) := by
  let g (v : V) (ω : Ω) := f ω * (hit (s.X i ω) v : ℝ)
  have hg (v : V) : Future s.X m i (g v) := by
    intro ω η he
    simp only [g, hf ω η he, he i le_rfl hi]
  calc
    _ = ∑ v, ∑ ω, μ ω * g v ω * (hit (s.X (i-2*s.u) ω) v : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      simp [g,hit,eq_comm]
    _ = ∑ v, ∑ ω, μ ω * g v ω * s.raw i ω v :=
      sum_congr rfl fun v _ => s.reverse_raw h hi hl (g v) (hg v) v
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      simp [g,hit]

end Forecast

end RangeTail
