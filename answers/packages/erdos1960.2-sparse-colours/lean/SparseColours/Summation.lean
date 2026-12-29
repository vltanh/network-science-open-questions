module

public import SparseColours.Failure

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

namespace Frame

variable (p : Frame V)
variable {δ : ℝ}

lemma tilted_base (r j : ℕ) (u : V) :
    (2 / Fintype.card V : ℝ) * mass p.L (tilt u j (p.erasedPay r u)) ≤
      p.A * Real.exp (((j:ℝ)+1) * p.A) * p.Q := by
  have hh := rest_mgf (incident u) p.L (z:=((j:ℝ)+1)) (by positivity) (p.paid_nn r)
  rw [incident_rate p.hn] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left p.hL (by positivity)))
    (p.base_bound r) (mass_nonneg _ (p.paid_nn _)) (Real.exp_pos _).le))
    (by positivity : 0 ≤ 2 / (Fintype.card V:ℝ))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right p.hL
    (mul_nonneg (Real.exp_pos (((j:ℝ)+1)*p.A)).le p.Q_nn)]

lemma tilted_slice (r j i : ℕ) (u : V) :
    mass p.L (slice (incident u) i (tilt u j (p.danger r u))) =
    ((j:ℝ)+1)^i * p.starSum r i u := by
  rw [starSum,← mass_mul]
  apply mass_congr
  intro x _
  unfold slice
  split
  · rename_i h
    rw [tilt,h]
  · simp

lemma tilted_danger (r j : ℕ) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    avg (fun u => mass p.L (tilt u j (p.danger r u))) ≤
      Real.exp (((j:ℝ)+1) * (23*p.A)) * p.scale δ := by
  have he (u : V) : mass p.L (tilt u j (p.danger r u)) =
      ∑ i ∈ range p.L, ((j:ℝ)+1)^i * p.starSum r i u := by
    rw [slices (incident u)]
    simp only [p.tilted_slice]
  simp only [he,avg_sum,mul_avg]
  have hA := p.apos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (series (by positivity : 0 ≤ ((j:ℝ)+1) * (23*p.A)) p.L) (p.scale_nn hδ))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← times_term,mul_assoc]
  exact mul_le_mul_of_nonneg_left (p.B_bound hδ h₁ r i) (by positivity)

lemma tilted_test (r j : ℕ) (u : V) :
    p.L * mass p.L (tilt u j (p.test r j u)) ≤ p.A *
      ((j:ℝ)^2 * (p.A * Real.exp (((j:ℝ)+1) * p.A) * p.Q) +
      ((j:ℝ)+1) * mass p.L (tilt u j (p.danger r u))) := by
  let d := 2 / (Fintype.card V:ℝ)
  have he : tilt u j (p.test r j u) = fun x => d *
      ((j:ℝ)^2 * (d * tilt u j (p.erasedPay r u) x) +
      ((j:ℝ)+1) * tilt u j (p.danger r u) x) := by
    funext x
    unfold tilt test d
    ring
  rw [he,mass_mul,mass_add,mass_mul,mass_mul,mass_mul,← mul_assoc]
  have hm (x : Graph V) : 0 ≤ tilt u j (p.erasedPay r u) x :=
    mul_nonneg (by positivity) (p.erasedPay_nn _ _ _)
  have hd (x : Graph V) : 0 ≤ tilt u j (p.danger r u) x :=
    mul_nonneg (by positivity) (p.danger_nn _ _ _)
  exact mul_le_mul p.hL (add_le_add
    (mul_le_mul_of_nonneg_left (p.tilted_base r j u) (sq_nonneg _)) le_rfl)
    (add_nonneg
      (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (mass_nonneg _ hm)))
      (mul_nonneg (by positivity) (mass_nonneg _ hd))) p.apos.le

def cap (A : ℝ) := A * (A+1) * Real.exp (23*A)

def growthRate (A : ℝ) := Real.exp (24*A+2)

lemma cap_nn {A : ℝ} (ha : 0 ≤ A) : 0 ≤ cap A := by unfold cap; positivity

lemma combine_series {A D Q : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ Q) (hd : Q ≤ D) (j : ℕ) :
    Real.exp (j*A) * (A * ((j:ℝ)^2 * (A * Real.exp (((j:ℝ)+1)*A) * Q) +
      ((j:ℝ)+1) * (Real.exp (((j:ℝ)+1) * (23*A)) * D))) ≤
      growthRate A ^j * (cap A * D) := by
  have hn := hq.trans hd
  have hb : ((j:ℝ)+1) ≤ Real.exp (2*j) :=
    (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr (by linarith))
  have hc : (j:ℝ)^2 ≤ Real.exp (2*j) := by
    rw [two_mul,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (by positivity)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  have he : Real.exp (((j:ℝ)+1)*A) ≤ Real.exp (((j:ℝ)+1)*(23*A)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hc (mul_le_mul (mul_le_mul_of_nonneg_left he ha) hd hq (by positivity))
      (by positivity) (by positivity)) (mul_le_mul_of_nonneg_right hb (by positivity)))
    ha) (Real.exp_pos _).le).trans_eq ?_
  unfold growthRate cap
  rw [← Real.exp_natCast_mul, show (j:ℝ)*(24*A+2) =
    j*A+2*j+(((j:ℝ)+1)*(23*A))-23*A by ring, Real.exp_sub, Real.exp_add,Real.exp_add]
  field_simp


/-- Test of the actual neighbour set in the graph left by star removal. -/
def witness (r : ℕ) (u : V) (x : Graph V) :=
  p.failure r u (neighbours u (removed (incident u) x)) (rest (incident u) x)

lemma witness_nn (r : ℕ) (u : V) (x : Graph V) : 0 ≤ p.witness r u x :=
  p.failure_nn _ _ _ _

lemma witness_slice (r j : ℕ) (u : V) :
    mass p.L (slice (incident u) j (p.witness r u)) ≤
    term p.A j * (Real.exp (j * p.A) * (p.A *
      ((j:ℝ)^2 * (p.A * Real.exp (((j:ℝ)+1) * p.A) * p.Q) +
      ((j:ℝ)+1) * mass p.L (tilt u j (p.danger r u))))) := by
  have := root_nonempty p.hn u
  refine (selection (incident u) p.L j (fun s x => p.failure r u (neighbours u s) x)
    (fun _ _ => p.failure_nn _ _ _ _)).trans ?_
  rw [incident_rate p.hn]
  refine mul_le_mul (term_mono (by positivity) p.hL _) ?_
    (avg_nonneg fun ω => mass_nonneg _ (p.failure_nn _ _ _)) (term_nn p.apos.le j)
  have hh := avg_le (fun ω : Stars u j => p.failure_bound r u (label_count ω))
  rw [avg_const] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (p.tilted_test r j u) (Real.exp_pos _).le)

lemma witness_average (r j : ℕ) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    avg (fun u => mass p.L (slice (incident u) j (p.witness r u))) ≤
      term p.A j * (growthRate p.A ^j * (cap p.A * p.scale δ)) := by
  have := p.inhabited
  refine (avg_le (p.witness_slice r j)).trans ?_
  simp only [mul_avg,avg_add,avg_const]
  refine mul_le_mul_of_nonneg_left ?_ (term_nn p.apos.le j)
  refine le_trans ?_ (combine_series p.apos.le p.Q_nn (p.scale_Q hδ) j)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (p.tilted_danger r j hδ h₁) (by positivity))) p.apos.le)
      (Real.exp_pos _).le

lemma all_witness (r : ℕ) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    avg (fun u => mass p.L (p.witness r u)) ≤
      Real.exp (growthRate p.A * p.A) * (cap p.A * p.scale δ) := by
  have he (u : V) := slices (incident u) p.L (p.witness r u)
  simp only [he,avg_sum]
  exact (sum_le_sum (fun j _ => p.witness_average r j hδ h₁)).trans
    (p.series_mul (Real.exp_pos _).le _ (mul_nonneg (cap_nn p.apos.le) (p.scale_nn hδ)) _)

end Frame

end SparseColours.Occ
