module

public import SelectiveTrace.Marked
public import SelectiveTrace.Wave
public import SelectiveTrace.Bounds

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SelectiveTrace

/-- Write an even trace as a sum of nonnegative powers. See `lem:positive`. -/
theorem spectralMoment {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (h : A.IsHermitian) (m : ℕ) (he : Even m) :
    (A^m).trace = ∑ j, |h.eigenvalues j|^m := by
  conv_lhs =>
    rw [h.spectral_theorem, ← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
      Matrix.trace_diagonal]
  refine sum_congr rfl fun i _ => ?_
  simpa using (he.pow_abs (h.eigenvalues i)).symm

/-- Bound the event by the even trace and a first moment. See `thm:detection`. -/
theorem detection {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
    (A : Ω → Matrix V V ℝ) (h : ∀ ω, (A ω).IsHermitian) (m : ℕ) (he : Even m)
    (B : Ω → Prop) (v : Ω → ℝ) (hv : ∀ ω, 0 ≤ v ω) (u : ℝ) (hu : 0 < u)
    (hb : ∀ ω, B ω → ∃ j, 2*u ≤ |(h ω).eigenvalues j| + v ω) :
    mass B ≤ (∑ ω, (A ω ^ m).trace)/u^m + (∑ ω, v ω)/u := by
  have hm : 0 < u^m := pow_pos hu m
  have cnt : mass B = ∑ ω, if B ω then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [mass]
  rw [cnt, sum_div, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  rw [spectralMoment _ (h ω) m he]
  have hn (i : V) := pow_nonneg (abs_nonneg ((h ω).eigenvalues i)) m
  have hs := div_nonneg (sum_nonneg (s := univ) (fun i _ => hn i)) hm.le
  have ht := div_nonneg (hv ω) hu.le
  by_cases hh : B ω
  · simp only [hh, ↓reduceIte]
    obtain ⟨j,hj⟩ := hb ω hh
    rcases le_total u (v ω) with hv'|hv'
    · exact (one_le_div hu).mpr hv' |>.trans (le_add_of_nonneg_left hs)
    have ha : u ≤ |(h ω).eigenvalues j| := by linarith
    have hl := pow_le_pow_left₀ hu.le ha m
    have hu' := hl.trans (single_le_sum (fun i _ => hn i) (mem_univ j))
    exact ((one_le_div hm).mpr hu').trans (le_add_of_nonneg_right ht)
  · simp only [hh, ↓reduceIte]
    exact add_nonneg hs ht

private theorem sumShift {J Ω : Type} [Fintype J] [Fintype Ω] {m : ℕ}
    (w : J → ℝ) (f : Ω → (Fin m → J) → ℝ) :
    (∑ ω, shifted w (f ω)) = shifted w (fun g => ∑ ω, f ω g) := by
  unfold shifted
  rw [sum_comm]
  simp only [mul_sum]

/-- Combine the signed contributions over the whole space. See `thm:comparison`. -/
theorem comparison {V J X Ω : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [Fintype X] [Fintype Ω]
    (w : J → ℝ) (A : Ω → J → Matrix V V ℝ) (m : ℕ) (he : Even m)
    (h : ∀ ω, (mix w (A ω)).IsHermitian)
    (P T : Ω → (Fin m → J) → X → Prop)
    (hp : ∀ ω g, (blocks (A ω) g).trace = mass (P ω g))
    (ht : ∀ ω g x, T ω g x → P ω g x)
    (B : Ω → Prop) (v : Ω → ℝ) (hv : ∀ ω, 0 ≤ v ω) (u : ℝ) (hu : 0 < u)
    (hb : ∀ ω, B ω → ∃ j, 2*u ≤ |(h ω).eigenvalues j| + v ω)
    (C D E : ℝ)
    (hc : shifted w (fun g => ∑ ω, mass (T ω g)) ≤ C)
    (hd : shifted w (fun g => ∑ ω, mass (fun x => P ω g x ∧ ¬ T ω g x)) ≤ D)
    (hz : (∑ ω, v ω) ≤ E) :
    mass B ≤ (C+D)/u^m + E/u := by
  refine (detection (fun ω => mix w (A ω)) h m he B v hv u hu hb).trans ?_
  refine add_le_add (div_le_div_of_nonneg_right ?_ (pow_nonneg hu.le m))
    (div_le_div_of_nonneg_right hz hu.le)
  simp_rw [fun ω => joins w (A ω) m (P ω) (T ω) (hp ω) (ht ω)]
  rw [sum_add_distrib, sumShift, sumShift]
  exact add_le_add hc hd

end SelectiveTrace
