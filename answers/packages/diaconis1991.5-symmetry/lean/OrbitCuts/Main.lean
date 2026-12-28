module

public import OrbitCuts.Cuts
public import OrbitCuts.Walks
public import OrbitCuts.Separate
public import OrbitCuts.Spectral

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace OrbitCuts

/-- Natural parameters for the prescribed orbit share in `thm:parameters`. -/
theorem parameters (D b N : ℕ) (hd : 2 ≤ D) (hb : 0 < b) (hn : 0 < N)
    (a ε : ℝ) (_ha : 0 < a) (he : 0 < ε) :
    ∃ q r : ℕ, 3 ≤ q ∧ 3 ≤ r ∧
      horizontal D q r N = vertical D r b ∧
      2*D*(q-1)*N < (q-2)*(r-2)*N ∧
      upper a q < a/2 + ε := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d+2 := ⟨D-2, by omega⟩
  let A := (d+2)^2*N
  obtain ⟨u, hu⟩ := exists_nat_gt (a/ε)
  let t := u+4*(d+2)+5
  let s := 2*b*A^d*t^(d+1)
  have hA : 0 < A := by unfold A; positivity
  have h₁ : t ≤ s :=
    le_trans (Nat.le_self_pow (by omega : d+1≠0) t) (Nat.le_mul_of_pos_left _ (by positivity))
  have h₂ : t ≤ A*t := Nat.le_mul_of_pos_left _ hA
  refine ⟨s+1,A*t+1,by omega,by omega,?_,?_,?_⟩
  · unfold horizontal vertical
    simp only [Nat.add_sub_cancel]
    rw [mul_pow]
    unfold s
    dsimp [A]
    ring
  · apply Nat.mul_lt_mul_of_pos_right _ hn
    have hs : s+1-1 ≤ 2*(s+1-2) := by omega
    calc
      _ ≤ 2*(d+2)*(2*(s+1-2)) := Nat.mul_le_mul_left _ hs
      _ = (s+1-2)*(4*(d+2)) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  · rw [Nat.cast_add, Nat.cast_one]
    have h₃ : (u:ℝ) < s := Nat.cast_lt.mpr (by omega)
    have hs := (div_lt_iff₀ he).mp (hu.trans h₃)
    have hp : 0 < (s:ℝ) := lt_of_le_of_lt (Nat.cast_nonneg u) h₃
    unfold upper
    rw [div_lt_iff₀ (by linarith : (0:ℝ) < 2 * (s+1-1))]
    linarith

/-- Evaluation of the half-coordinate bound in `lem:half`. -/
theorem halfCut (D q r N b B t : ℝ) (_hd : 0 < D) (hq : 1 < q) (_hr : 1 < r)
    (_hn : 0 < N) (_hb : 0 < b) (hB : 0 < B) (ht : 0 < t)
    (he : D^2 * (q-1) * (r-1) * N = 2*b*t) :
    D * ((q+1)/2 * D * (r-1) * N) / (2*B*t) = upper (b/B) q := by
  unfold upper
  rw [div_eq_div_iff (by positivity) (by linarith)]
  field_simp
  linarith [congrArg (fun z : ℝ => (q+1)*z) he]

/-- The dense complement estimate in `lem:rigid`. -/
theorem rigid (n k v c : ℝ) (hn : 8 ≤ n) (hk : 0 < k) (hs : 2*k ≤ n)
    (hv : k*(n-4) ≤ v) (hc : v - k*(k-1) ≤ c) :
    1/4 ≤ c/v := by
  have hv₀ : 0 < v := lt_of_lt_of_le (mul_pos hk (by linarith)) hv
  rw [div_le_div_iff₀ (by norm_num) hv₀]
  nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hs), mul_nonneg hk.le (sub_nonneg.mpr hn)]

end OrbitCuts
