module

public import LastCycles.PopulationDrift

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A V : Type} [Fintype A] [Fintype V]
  {d n k M i t : ℕ} {x h S : ℝ}
  {E H : Finset (A × A)} {q : A → ℕ} {f : A ↪ V} {G J : Graph V}
  {a b : A} {u v : V} {e : A × A} {R : Profile A}
variable {m η c C : ℝ}
variable {j : ℕ}

def discrepancy (j : ℕ) (G : Graph V) (x : ℝ) := freq j G - poisson j x

def energy (d : ℕ) (G : Graph V) (x : ℝ) :=
  ∑ j ∈ range (d+1), discrepancy j G x ^ 2

lemma energy_nonneg (d : ℕ) (G : Graph V) (x : ℝ) : 0 ≤ energy d G x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma energy_self (hj : j ≤ d) (G : Graph V) (x : ℝ) :
    discrepancy j G x ^ 2 ≤ energy d G x :=
  single_le_sum (f:=fun k => discrepancy k G x ^ 2) (fun _ _ => sq_nonneg _)
    (mem_range.mpr (by omega))

lemma energy_empty (V : Type) [Fintype V] (hV : 0 < sizeR V) (d : ℕ) :
    energy d (emptyGraph : Graph V) 0 = 0 := by
  apply sum_eq_zero
  intro j _
  cases j with
  | zero => simp [discrepancy,freq,avail,active]
  | succ j =>
    have ha : avail (j+1) (emptyGraph : Graph V) = sizeR V := by
      simp [avail,active,sizeR]
    rw [discrepancy,freq,ha,inv_mul_cancel₀ hV.ne',poisson_one (by omega)]
    norm_num

lemma discrepancy_bound (hx : 0 ≤ x) (j : ℕ) (G : Graph V) :
    |discrepancy j G x| ≤ 1 := by
  rw [discrepancy,abs_le]
  have hh := freq_bounds j G
  constructor <;> linarith [poisson_nonneg j hx,poisson_le j hx]

lemma poisson_slope (j : ℕ) (_hx : 0 ≤ x) (hh : 0 < h) :
    ∃ y ∈ Set.Icc x (x+h), poisson j (x+h) - poisson j x =
      h*(poisson (j-1) y - poisson j y) := by
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (poisson j)
    (fun z => poisson (j-1) z - poisson j z) (lt_add_of_pos_right x hh)
    (fun t _ => (poisson_deriv _ t).continuousAt.continuousWithinAt)
    (fun t _ => poisson_deriv _ t)
  rw [add_sub_cancel_left,eq_div_iff hh.ne'] at he
  exact ⟨y,Set.Ioo_subset_Icc_self hy,by rw [mul_comm,he]⟩

lemma poisson_change (j : ℕ) {z : ℝ} (hx : 0 ≤ x) (hz : x ≤ z) :
    |poisson j z - poisson j x| ≤ z-x := by
  rcases hz.eq_or_lt with e|e
  · simp [e]
  obtain ⟨y,hy,he⟩ := poisson_slope j hx (sub_pos.mpr e)
  rw [add_sub_cancel] at he
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr hz)]
  have hy' := hx.trans hy.1
  apply mul_le_of_le_one_right (sub_nonneg.mpr hz)
  rw [abs_le]
  constructor <;> linarith [poisson_mono j hy',poisson_nonneg (j-1) hy',poisson_le j hy']

lemma poisson_remainder (j : ℕ) (hx : 0 ≤ x) (hh : 0 < h) :
    |poisson j (x+h)-poisson j x - h*(poisson (j-1) x-poisson j x)| ≤ 2*h^2 := by
  obtain ⟨z,hz,he⟩ := poisson_slope j hx hh
  rw [he,← mul_sub,abs_mul,abs_of_pos hh]
  have h₁ := abs_le.mp (poisson_change j hx hz.1)
  have h₂ := abs_le.mp (poisson_change (j-1) hx hz.1)
  rw [show 2*h^2 = h*(2*h) by ring]
  apply mul_le_mul_of_nonneg_left _ hh.le
  rw [abs_le]
  constructor <;> linarith [hz.2]

lemma discrepancy_change (s : Bulk d i m G) (hp : (u,v) ∈ options d univ G)
    (hx : 0 ≤ x) (j : ℕ) :
    |discrepancy j (link G u v) (x+stepSize d G) - discrepancy j G x| ≤ 3*stepSize d G := by
  have h₁ := abs_le.mp (freq_change s hp j)
  have h₂ := abs_le.mp (poisson_change j hx (le_add_of_nonneg_right s.step.le))
  rw [discrepancy,discrepancy,abs_le]
  constructor <;> linarith

lemma discrepancy_drift (s : Bulk d i m G) (hj : j ≤ d) (hx : 0 ≤ x) :
    |mean d G (fun J => discrepancy j J (x+stepSize d G)) - discrepancy j G x -
      stepSize d G * (discrepancy (j-1) G x - discrepancy j G x)| ≤
      (6+m*d) * stepSize d G ^ 2 := by
  have hh := abs_le.mp (freq_drift s hj)
  have he := abs_le.mp (poisson_remainder j hx s.step)
  unfold discrepancy
  rw [mean_sub _ _ (freq j) (fun _ => poisson j _),mean_const s.toStage,
    mean_drift s.toStage,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hh.1 s.step.le,
    mul_le_mul_of_nonneg_left hh.2 s.step.le]

end LastCycles
